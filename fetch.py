"""Populate a fresh Windows or Linux extraction with the pinned Lake dependencies."""
import os
from pathlib import Path
import sys
import replay

root = replay.ROOT
os.chdir(root)
if (root / ".lake/packages").exists():
    raise SystemExit("Use a fresh checkout or use the installed packages with replay.py")
os.environ["LEAN_NUM_THREADS"] = "1"
os.environ["MATHLIB_CACHE_DIR"] = str(root / ".lake/downloads")
# Fetch the transitive dependencies of the project's explicit Mathlib imports.
modules = sorted({line.split()[1] for source in Path("Research").rglob("*.lean")
                  for line in source.read_text(encoding="utf8").splitlines()
                  if line.startswith("import Mathlib.")})
if not modules:
    raise SystemExit("Missing Mathlib imports")
manifest = Path("lake-manifest.json").read_bytes()
with replay.exclusive_verification():
    work = root / ".lake/setup"
    work.mkdir()
    try:
        replay.invoke(work, "cache", ["lake", "exe", "cache", "get", *modules], 1800, {})
    except Exception:
        for path in work.iterdir():
            print(path.read_text(encoding="utf8", errors="replace"), file=sys.stderr)
        raise
if Path("lake-manifest.json").read_bytes() != manifest:
    raise SystemExit("Lake changed the pinned manifest")
print("Cache installed. Run replay.py to validate the package revisions and compile.")
