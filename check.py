"""Check the distribution and optionally compare a completed replay to the reference."""
import hashlib
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
def require(test, message):
    if not test:
        raise SystemExit(message)

def load(path):
    return json.loads(path.read_bytes())

inventory = {}
for line in (root / "SHA256SUMS").read_text(encoding="utf8").splitlines():
    value, name = line.split("  ", 1)
    require(name not in inventory and not Path(name).is_absolute() and ".." not in Path(name).parts, "Invalid checksum entry")
    inventory[name] = value
    require(hashlib.sha256((root / name).read_bytes()).hexdigest() == value, "Mismatch " + name)
ref = root / "reference"
sources = load(ref / "source-sha256.json")
require({p.relative_to(root).as_posix() for p in (root/"Research").rglob("*.lean")} == set(sources), "Source inventory mismatch")
require(all(inventory.get(k) == v for k, v in sources.items()), "Source checksum mismatch")
require(len(sys.argv) <= 2, "Usage: python check.py [REPLAY_DIRECTORY]")
print("Matched", len(inventory), "distribution files.")
if len(sys.argv) == 2:
    run = Path(sys.argv[1])
    expected = load(ref/"audit.json")
    actual = load(run/"audit.json")
    linux = expected["toolchain"].replace("x86_64-w64-windows-gnu", "x86_64-unknown-linux-gnu")
    require(actual["toolchain"] in (expected["toolchain"], linux), "Toolchain mismatch")
    require(actual["axioms"] == expected["axioms"], "Axiom mismatch")
    require((run/"closure.stdout").read_text(encoding="utf8") == (ref/"closure.stdout").read_text(encoding="utf8"), "Closure mismatch")
    guards = load(run/"guards.json")
    require(guards.keys() == load(ref/"results.json")["runs"][0]["guards"].keys(), "Incomplete guard log")
    for key, record in guards.items():
        require(record["exit_code"] == 0 and record["stop_reason"] is None, "Guard failure " + key)
        require((run/(key+".stderr")).stat().st_size == 0, "Unexpected diagnostics " + key)
        log = (run/(key+".stdout")).read_text(encoding="utf8")
        require(not any(s in log for s in ("sorryAx", "warning:", "error:")), "Unexpected output " + key)
    print("Matched named axiom reports and closure. All guard records passed.")
