#!/usr/bin/env python3
"""Verify the submitted MICA-OMT files, native sources and checksums."""
from pathlib import Path
import hashlib,json

ROOT=Path(__file__).resolve().parents[1]

def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1048576),b''):h.update(block)
    return h.hexdigest()

def main():
    manifest=json.loads((ROOT/'release.json').read_text())
    assert manifest['name']=='MICA-OMT' and manifest['version']=='1.0.0'
    for name,expected in manifest['files'].items():
        relative=Path(name)
        assert not relative.is_absolute() and '..' not in relative.parts,name
        path=ROOT/relative
        assert path.is_file() and not path.is_symlink() and sha(path)==expected,name
    checksums={}
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        expected,name=line.split('  ',1)
        assert name not in checksums,name
        checksums[name]=expected
    assert set(checksums)==set(manifest['files'])|{'release.json'}
    for name,expected in checksums.items():assert sha(ROOT/name)==expected,name
    for name in manifest['executables']:assert (ROOT/name).stat().st_mode&0o111,name
    assert sha(ROOT/'solver/mica-omt')==manifest['binary_sha256']
    assert sha(ROOT/'dependencies.lock.json')==manifest['dependencies_lock_sha256']
    assert all(sha(ROOT/name)==expected for name,expected in manifest['native_sources'].items())
    bundled=[row for row in json.loads((ROOT/'evaluation/inputs.json').read_text()) if 'bundled_path' in row]
    assert len(bundled)==566
    for row in bundled:assert sha(ROOT/row['bundled_path'])==row['sha256'],row['name']
    print(json.dumps(dict(valid=True,name=manifest['name'],version=manifest['version'],
                          files=len(checksums),native_files=len(manifest['native_sources']),
                          binary_sha256=manifest['binary_sha256'])))

if __name__=='__main__':main()
