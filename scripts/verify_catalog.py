#!/usr/bin/env python3
"""Verify SHA-256 file hashes, clean-room boundary (0 engine files), and Merkle root in CATALOG.json."""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOG = ROOT / "CATALOG.json"

ALLOWED_TOP = {
    ".gitignore",
    ".zenodo.json",
    "CITATION.cff",
    "LICENSE",
    "README.md",
    "verify_all.sh",
}
ALLOWED_DIRS = ("certs/", "paper/", "proofs/", "scripts/", "smt2/")
FORBIDDEN_ENGINE_EXTS = {
    ".c",
    ".cc",
    ".cpp",
    ".cxx",
    ".h",
    ".hh",
    ".hpp",
    ".s",
    ".S",
    ".asm",
    ".o",
    ".a",
    ".so",
    ".dylib",
    ".olean",
    ".pyc",
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def compute_merkle(entries: list[dict]) -> str:
    h = hashlib.sha256()
    for e in sorted(entries, key=lambda x: x["path"]):
        h.update(f"{e['path']}:{e['bytes']}:{e['sha256']}\n".encode("utf-8"))
    return h.hexdigest()


def is_clean_room_path(rel: str) -> bool:
    if rel in ALLOWED_TOP:
        return True
    if any(rel.startswith(d) for d in ALLOWED_DIRS):
        name = Path(rel).name
        if name == ".DS_Store" or "__pycache__/" in rel:
            return False
        return True
    return False


def build_catalog() -> dict:
    entries = []
    for p in sorted(ROOT.rglob("*")):
        if p.is_dir():
            continue
        rel = p.relative_to(ROOT).as_posix()
        if not is_clean_room_path(rel):
            continue
        if p.suffix in FORBIDDEN_ENGINE_EXTS:
            raise RuntimeError(f"FORBIDDEN_ENGINE_FILE_IN_CLEAN_ROOM: {rel}")
        entries.append({
            "path": rel,
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
        })
    return {
        "repository": "wirkung-research/ym4d-all13",
        "version": "2.2.2",
        "license": "PolyForm-Noncommercial-1.0.0",
        "file_count": len(entries),
        "merkle_root": compute_merkle(entries),
        "files": entries,
    }


def main() -> int:
    if "--build" in sys.argv:
        cat = build_catalog()
        CATALOG.write_text(json.dumps(cat, indent=2) + "\n", encoding="utf-8")
        print(f"CATALOG_BUILT | files={cat['file_count']} | merkle_root={cat['merkle_root']}")
        return 0
    cat = json.loads(CATALOG.read_text(encoding="utf-8"))
    errors = []
    for e in cat["files"]:
        rel = e["path"]
        if Path(rel).suffix in FORBIDDEN_ENGINE_EXTS or not is_clean_room_path(rel):
            errors.append(f"FORBIDDEN_OR_OUTSIDE_CLEAN_ROOM: {rel}")
            continue
        fp = ROOT / rel
        if not fp.is_file():
            errors.append(f"MISSING: {rel}")
            continue
        sz = fp.stat().st_size
        dig = sha256_file(fp)
        if sz != e["bytes"] or dig != e["sha256"]:
            errors.append(f"MISMATCH: {rel}")
    root = compute_merkle(cat["files"])
    if root != cat["merkle_root"]:
        errors.append(f"MERKLE_MISMATCH: expected {cat['merkle_root']} got {root}")
    if errors:
        for err in errors:
            print(err)
        return 1
    print(f"CATALOG_VERIFY_OK | files={len(cat['files'])} | engine_files=0 | merkle_root={root}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
