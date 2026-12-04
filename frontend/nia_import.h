#pragma once
#include <stdexcept>
#include <string>
#include "../src/nia_omt_source_view.h"

namespace nia { namespace embedded {

struct ImportOptions {
    bool preprocess = true;
    bool keep_definitions = false;
};

class ImportError : public std::runtime_error {
public:
    using std::runtime_error::runtime_error;
};

// Parse/preprocess exactly one scalar integer OMT query into NIA_LS_OMT v1.
// This owns a private Z3 context, uses only parsing/tactics, and never searches.
std::string convert_text(std::string const& source, std::string const& source_name = "",
                         ImportOptions const& options = ImportOptions{});

struct ImportBundle {
    std::string native_text;
    omt::SourceViewHandle source_view;
};

// Ordinary native import followed by lazy construction of the model
// converters. Replay uses the pinned source and must reproduce the native IR
// byte for byte before its converter can supply a source assignment.
ImportBundle convert_with_deferred_source_view(std::string source, const std::string& source_name,
                                              const ImportOptions& options);

// Explicit opt-in prototype. The existing convert_text path still releases its
// private context before returning. This path retains both public goal model
// converters and their context. No satisfiability search is performed.
// cached_view is a nullable single-entry import cache, reused only for identical
// source bytes, source name and options on the creating process/thread.
ImportBundle convert_with_source_view(std::string const& source, std::string const& source_name = "",
                                     ImportOptions const& options = ImportOptions{},
                                     omt::SourceViewHandle const& cached_view = {});

} }
