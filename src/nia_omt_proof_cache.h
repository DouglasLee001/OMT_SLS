#pragma once

#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <functional>
#include <stdexcept>
#include <string>
#include <utility>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

namespace nia {

// Values only: a record can cross fork() without retaining any Z3 context or
// AST. The caller compares the complete source, objective and direction before
// consuming the opaque lemma payload. It is never a cached solver answer.
struct OmtProofCacheRecord {
    std::string source;
    std::string original_objective;
    std::string direction;
    std::string filtered_source;
    std::string proof_state;
};

// One private slot shared by successive proof workers. Its owner must kill and
// reap the previous worker before another worker accesses the slot. A commit
// word is written last; interrupted writes and malformed records are misses.
// This is an internal accidental-corruption checksum, not an authentication or
// source identity mechanism. Exact source identity is the caller's contract.
class OmtProofDiskCache {
public:
    using Checkpoint = std::function<void()>;
    static constexpr std::size_t max_record_bytes = 16 * 1024 * 1024;

    OmtProofDiskCache() {
        char name[] = "/tmp/omt-proof-cache-XXXXXX";
        descriptor_ = ::mkstemp(name);
        if (descriptor_ < 0) throw std::runtime_error("cannot create private proof cache");
        if (::unlink(name) != 0) {
            ::close(descriptor_); descriptor_ = -1;
            throw std::runtime_error("cannot unlink private proof cache");
        }
        if (::fcntl(descriptor_, F_SETFD, FD_CLOEXEC) != 0) {
            ::close(descriptor_); descriptor_ = -1;
            throw std::runtime_error("cannot protect private proof cache descriptor");
        }
    }
    ~OmtProofDiskCache() { if (descriptor_ >= 0) ::close(descriptor_); }
    OmtProofDiskCache(const OmtProofDiskCache&) = delete;
    OmtProofDiskCache& operator=(const OmtProofDiskCache&) = delete;

    int fd() const noexcept { return descriptor_; }

    bool read(OmtProofCacheRecord& result, const Checkpoint& checkpoint = {}) const {
        check(checkpoint);
        std::array<unsigned char, header_bytes> header{};
        if (!read_bytes(header.data(), header.size(), 0, checkpoint)) return false;
        if (std::memcmp(header.data(), magic(), 8) != 0 ||
            decode(header.data() + 8) != committed) return false;
        const auto size = decode(header.data() + 16);
        if (size < 5 * 8 || size > max_record_bytes - header_bytes) return false;
        struct stat status{};
        if (::fstat(descriptor_, &status) != 0 || status.st_size < 0 ||
            static_cast<std::uint64_t>(status.st_size) != header_bytes + size) return false;
        check(checkpoint);
        std::string payload(static_cast<std::size_t>(size), '\0');
        if (!read_bytes(&payload[0], payload.size(), header_bytes, checkpoint) ||
            checksum(payload, checkpoint) != decode(header.data() + 24)) return false;
        OmtProofCacheRecord candidate;
        std::size_t offset = 0;
        for (auto* field : {&candidate.source, &candidate.original_objective,
                            &candidate.direction, &candidate.filtered_source,
                            &candidate.proof_state}) {
            check(checkpoint);
            if (payload.size() - offset < 8) return false;
            const auto length = decode(reinterpret_cast<const unsigned char*>(payload.data() + offset));
            offset += 8;
            if (length > payload.size() - offset) return false;
            field->assign(payload.data() + offset, static_cast<std::size_t>(length));
            offset += static_cast<std::size_t>(length);
        }
        if (offset != payload.size()) return false;
        check(checkpoint);
        result = std::move(candidate); // A miss never partially changes the output.
        return true;
    }

    void write(const OmtProofCacheRecord& value, const Checkpoint& checkpoint = {}) {
        check(checkpoint);
        std::size_t size = 5 * 8;
        for (const auto* field : {&value.source, &value.original_objective,
                                 &value.direction, &value.filtered_source,
                                 &value.proof_state}) {
            check(checkpoint);
            if (field->size() > max_record_bytes - header_bytes - size)
                throw std::length_error("proof cache record exceeds 16 MiB");
            size += field->size();
        }
        std::string payload;
        payload.reserve(size);
        for (const auto* field : {&value.source, &value.original_objective,
                                 &value.direction, &value.filtered_source,
                                 &value.proof_state}) {
            unsigned char length[8]; encode(length, field->size());
            payload.append(reinterpret_cast<const char*>(length), 8);
            for (std::size_t offset = 0; offset < field->size();) {
                check(checkpoint);
                const auto count = std::min(chunk_bytes, field->size() - offset);
                payload.append(field->data() + offset, count);
                offset += count;
            }
        }
        std::array<unsigned char, header_bytes> header{};
        std::memcpy(header.data(), magic(), 8);
        encode(header.data() + 16, payload.size());
        encode(header.data() + 24, checksum(payload, checkpoint));

        // First retire the old record. No cancellation check is needed between
        // invalidation and header installation: both states are explicit misses.
        const unsigned char invalid[8]{};
        write_bytes(invalid, sizeof(invalid), 8, checkpoint);
        if (::ftruncate(descriptor_, static_cast<off_t>(header_bytes + payload.size())) != 0)
            throw std::runtime_error("cannot size private proof cache");
        write_bytes(header.data(), header.size(), 0, checkpoint);
        write_bytes(payload.data(), payload.size(), header_bytes, checkpoint);
        check(checkpoint);
        unsigned char commit[8]; encode(commit, committed);
        write_bytes(commit, sizeof(commit), 8, checkpoint);
    }

private:
    static constexpr std::size_t header_bytes = 32;
    static constexpr std::size_t chunk_bytes = 65536;
    static constexpr std::uint64_t committed = UINT64_C(0x4354434143484531);
    int descriptor_ = -1;

    static const char* magic() { return "OMTPC001"; }
    static void check(const Checkpoint& checkpoint) { if (checkpoint) checkpoint(); }
    static void encode(unsigned char* target, std::uint64_t value) {
        for (unsigned i = 0; i < 8; ++i) { target[i] = value & 255; value >>= 8; }
    }
    static std::uint64_t decode(const unsigned char* source) {
        std::uint64_t value = 0;
        for (unsigned i = 0; i < 8; ++i) value |= std::uint64_t(source[i]) << (8 * i);
        return value;
    }
    static std::uint64_t checksum(const std::string& payload, const Checkpoint& checkpoint) {
        std::uint64_t value = UINT64_C(14695981039346656037);
        for (std::size_t i = 0; i < payload.size(); ++i) {
            if ((i & (chunk_bytes - 1)) == 0) check(checkpoint);
            value ^= static_cast<unsigned char>(payload[i]);
            value *= UINT64_C(1099511628211);
        }
        return value;
    }
    bool read_bytes(void* target, std::size_t size, off_t offset,
                    const Checkpoint& checkpoint) const {
        auto* bytes = static_cast<unsigned char*>(target);
        for (std::size_t done = 0; done < size;) {
            check(checkpoint);
            const auto count = ::pread(descriptor_, bytes + done,
                                      std::min(chunk_bytes, size - done), offset + done);
            if (count < 0 && errno == EINTR) continue;
            if (count <= 0) return false;
            done += static_cast<std::size_t>(count);
        }
        return true;
    }
    void write_bytes(const void* source, std::size_t size, off_t offset,
                     const Checkpoint& checkpoint) {
        const auto* bytes = static_cast<const unsigned char*>(source);
        for (std::size_t done = 0; done < size;) {
            check(checkpoint);
            const auto count = ::pwrite(descriptor_, bytes + done,
                                       std::min(chunk_bytes, size - done), offset + done);
            if (count < 0 && errno == EINTR) continue;
            if (count <= 0) throw std::runtime_error("cannot write private proof cache");
            done += static_cast<std::size_t>(count);
        }
    }
};
} // namespace nia
