"""Match the literal tables used by both Lean verifiers to the serialized machines."""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARTIFACT = HERE.parent.parent / "zf191"
sys.path.insert(0, str(ARTIFACT))
from verify import BASE, INC, DEC, read_table

table = read_table(ARTIFACT / "zf191.tm", 191,
                   "dda915a0231d1f13cadf1095c860c9f0064193c46cc787d7d42cab2bfef9360a")
original = read_table(BASE / "data/zf192.tm", 192,
                      "be1db915a6f40e37a601d3cb54bc0cf0d9597bdf0c75e97098cf4c201c6d5585")
literal = (HERE / "Startup191.lean").read_text().split("def machineRows :", 1)[1].split("]", 1)[0]
rows = re.findall(r"⟨(true|false), (true|false), (\d+)⟩", literal, re.IGNORECASE)
assert [(int(w.lower() == "true"), 1 if d.lower() == "true" else -1, int(q))
        for w, d, q in rows] == table
packed_file = (ARTIFACT / "kernel/Table.lean").read_text()
packed = int(re.search(r"def t : Nat := (0x[0-9a-f]+)", packed_file)[1], 16)
assert packed == sum((4*q + 2*(d == 1) + w) << (12*i)
                     for i, (w, d, q) in enumerate(table))
old_literal = (HERE / "RegisterTrace191.lean").read_text().split("def oldRows :", 1)[1].split("]", 1)[0]
rows = re.findall(r"⟨(\d+),(false|true),(false|true),(false|true),(\d+)⟩", old_literal)
states = set(INC + DEC + (96, 111, 124, 125, 134))
required = {(q, b) for q in states for b in (0, 1)} | {(117, 1), (129, 1)}
assert len(rows) == len(required) == 56
for q, b, w, d, t in rows:
    q, b = int(q), int(b == "true")
    required.remove((q, b))
    assert original[2*q+b] == (int(w == "true"), 1 if d == "true" else -1, int(t))
assert not required
print("Both Lean machine tables match all 382 literal rows. All 56 original protocol rows match ZF192.")
