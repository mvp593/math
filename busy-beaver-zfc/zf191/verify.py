"""Independent audit of the serialized ZF191 witness against ZF192's source.
Run with Python 3 in its normal mode so all assertions are enabled.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "upstream/ZF192"
PERM = (0, 2, 5, 8, 1, 3, 4, 7, 6)
INC = (79, 59, 42, 26, 67, 69, 49, 52, 33, 89, 102)
DEC = (118, 106, 91, 74, 56, 70, 51, 36, 50, 66, 103)


def label(q):
    assert q != 86
    return q - (q > 86)


def checked(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    return data.decode()


def read_table(path, states, digest):
    table = []
    for line in checked(path, digest).splitlines():
        q, b, w, d, target = line.split()
        assert (int(q), int(b)) == divmod(len(table), 2)
        assert w in ("0", "1") and d in ("L", "R") and 0 <= int(target) <= states
        table.append((int(w), -1 if d == "L" else 1, int(target)))
    assert len(table) == states * 2
    return table


def read_sites():
    source = checked(BASE / "ProofSources/ZF192/Machine/Decoder/SourceData.lean",
                     "d2a4bc63b8dbe87c33918e5f63499df28d3df49b1f5efdb97a939d5697810d4d")
    result = []
    for code, instr in re.findall(r'\((0x[0-9a-f]+|0), (none|some \([^)]*\)|some \.halt)\)', source):
        if instr == "none":
            result.append(None)
            continue
        code = int(code, 16)
        word = ((1 << 47) - 1) ^ (1 << 39) ^ (1 << 46)
        for j in range(code.bit_length() - 1):
            word ^= ((code >> j) & 1) << (38-j)
        parts = instr.removeprefix("some ").strip("()").split()
        result.append((word, parts[0][1:], *map(int,parts[1:])))
    assert len(result) == 3689
    return result


def run_window(table, q, pos, bits, stop):
    for n in range(1, 401):
        assert 0 <= pos < 47 and q < 191
        b = (bits >> pos) & 1
        w, d, q = table[2*q+b]
        bits ^= (w ^ b) << pos
        pos += d
        if stop(q,pos):
            return q, pos, bits, n
    raise ValueError("interface ran out of steps")


def decode(table, sites):
    counts, returns = Counter(), 0
    root, success, zero = map(label, (157,117,129))
    def at_root(q,p): return (q,p) == (root,38)
    for site in sites:
        if site is None: continue
        word, op, *args = site
        counts[op] += 1
        if op == "halt":
            run_window(table,root,38,word,lambda q,p:q == 191)
        elif op == "jump":
            _,_,out,_ = run_window(table,root,38,word,at_root)
            assert out == sites[args[0]][0]
        else:
            assert op in ("inc","dec")
            q,_,handoff,_ = run_window(table,root,38,word,lambda q,p:p == 0)
            chain = INC if op == "inc" else DEC
            assert q == label(chain[PERM[args[0]]+2]) and handoff & 1
            arms = [(success,args[1])] if op == "inc" else [(zero,args[1]),(success,args[2])]
            for state, target in arms:
                _,_,out,_ = run_window(table,state,1,handoff,at_root)
                assert out == sites[target][0]
                returns += 1
    assert sum(counts.values()) == 3379 and returns == 4339
    print("Source operations",dict(counts),"checked return paths",returns)


def distinguishing_bit(original, sites):
    counts = Counter()
    for site in sites:
        if site is None or site[1] != "dec": continue
        word, _, reg, *_ = site
        q, pos = 157, 38
        while pos:
            b = (word >> pos) & 1
            if q in (38,86) and b == 1:
                previous = (word >> (pos+1)) & 1
                counts[q,reg,previous] += 1
            w,d,q = original[2*q+b]
            word ^= (w ^ b) << pos
            pos += d
    assert counts == {(38,2,1):84, (86,6,0):345}, counts
    print("Old decrement leaf, logical register, look-back bit",dict(counts))


def registers(table, original):
    # Both rows of every selector and arithmetic state, plus the padding
    # sweeps in the two returns. Their read-zero actions enter the finite window.
    states = set(INC + DEC + (96,111,124,125,134))
    checked_rows = [(q,b) for q in states for b in range(2)] + [(117,1),(129,1)]
    for q,b in checked_rows:
        w,d,t = original[2*q+b]
        assert table[2*label(q)+b] == (w,d,label(t))
    print("Unbounded register protocol and padding", len(checked_rows), "identical rows")


def startup(table, initial_word):
    ones = set()
    q = head = 0
    for _ in range(15940):
        assert q < 191
        b = int(head in ones)
        w,d,q = table[2*q+b]
        (ones.add if w else ones.discard)(head)
        head += d
    assert (q,head) == (label(157),-22)
    word = sum((head-38+j in ones) << j for j in range(47))
    assert word == initial_word
    cursor = head - 39
    while cursor in ones: cursor -= 1
    gate = cursor
    assert gate-1 not in ones
    cursor -= 2
    values=[]
    for _ in range(9):
        start=cursor
        while cursor in ones: cursor -= 1
        assert cursor < start
        values.append(start-cursor-1)
        cursor -= 1
    assert all(cell > cursor for cell in ones)
    assert values == [2]+[0]*8
    tail = sorted(cell-head for cell in ones if cell>head+8)
    print("Blank step 15940", "state",q,"head",head,"PC 22","registers",values)
    print("Padding beyond window",head-39-gate,"gate",gate,gate-1,"total ones",len(ones))
    print("Set bits of finite right tail relative to head",tail)


if __name__ == "__main__":
    if not __debug__: raise RuntimeError("run without -O")
    original = read_table(BASE/"data/zf192.tm",192,
                          "be1db915a6f40e37a601d3cb54bc0cf0d9597bdf0c75e97098cf4c201c6d5585")
    table = read_table(HERE/"zf191.tm",191,
                       "dda915a0231d1f13cadf1095c860c9f0064193c46cc787d7d42cab2bfef9360a")
    assert sorted(PERM) == list(range(9))
    sites = read_sites()
    startup(table,sites[22][0])
    distinguishing_bit(original,sites)
    decode(table,sites)
    registers(table,original)
