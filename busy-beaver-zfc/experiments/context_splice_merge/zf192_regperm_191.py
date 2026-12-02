#!/usr/bin/env python3
"""Search the register-slot permutation family for a 191-state ZF192 edit.

The source interfaces are replayed from their exact 47-cell code windows.
Selector-entry rows are re-targeted by the number of zero address bits still
to scan after that entry.  Control 86 is then represented by 38's two real
read branches.  This is a finite source-interface and blank-startup check.
"""
from __future__ import annotations

import itertools
import json
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from context_mealy import rows as OLD, entries, I, D, frame, here

OUT = here / "context_splice_merge"
HALT = 192
START = 157
CENTER = 38
FUEL = 400


def trace_decoder(pc):
    bits, op, args = entries[pc]
    tape = frame(bits)
    q, p = START, CENTER
    events = []
    for _ in range(FUEL):
        if not 0 <= p < 47:
            raise ValueError((pc, "escape", q, p))
        b = tape[p]
        w, d, n = OLD[q, b]
        events.append((q, b, p, w, d, n))
        tape[p] = w
        p += d
        q = n
        if op in ("inc", "dec") and p == 0:
            return (q, p, tape), events
        if op == "jump" and (q, p) == (START, CENTER):
            return (q, p, tape), events
        if op == "halt" and q == HALT:
            return (q, p, tape), events
    raise ValueError((pc, "fuel", q, p))


def selector_edge_uses():
    """Collect constraints for every direct external-to-ladder row."""
    uses = defaultdict(list)
    for pc, instruction in enumerate(entries):
        if instruction is None:
            continue
        _, op, args = instruction
        if op not in ("inc", "dec"):
            continue
        reg = args[0]
        ladder = I if op == "inc" else D
        ladder_set = set(ladder[2:])
        _, events = trace_decoder(pc)
        edges = [j for j, e in enumerate(events)
                 if e[0] not in ladder_set and e[5] in ladder_set]
        if len(edges) != 1:
            raise ValueError((pc, op, reg, "expected one selector edge", edges))
        j = edges[0]
        q, b, pos, _, _, target = events[j]
        k = sum(e[1] == 0 for e in events[j + 1:] if e[0] in ladder_set)
        old_depth = ladder.index(target)
        if old_depth != reg + 2 + k:
            raise ValueError((pc, q, b, op, reg, k, old_depth))
        uses[q, b].append((op, reg, k, pc, pos, old_depth))
    return uses


USES = selector_edge_uses()


def enumerate_permutations():
    # Requirements established by the register-zero checkpoint, the q38
    # branch's prior-bit polarity, and the shared (20,0) address edge.
    for pi in itertools.permutations(range(9)):
        if (pi[0] != 0 or pi[6] != pi[2] - 1 or
                pi[6] != pi[5] + 1 or pi[2] + 3 >= len(D)):
            continue
        targets = {}
        valid = True
        for edge, edge_uses in USES.items():
            # q38,1 is the explicit real-selector read-back branch below.
            # q86 rows are replaced by q38's two branch rows.
            if edge in ((38, 1), (86, 0), (86, 1)):
                continue
            dests = set()
            for op, reg, k, pc, pos, _ in edge_uses:
                chain = I if op == "inc" else D
                depth = pi[reg] + 2 + k
                if depth >= len(chain):
                    valid = False
                    break
                dests.add(chain[depth])
            if not valid or len(dests) != 1:
                valid = False
                break
            dest = next(iter(dests))
            targets[edge] = dest
        if valid:
            yield pi, targets


def candidate(pi, targets):
    tab = dict(OLD)
    for edge, dest in targets.items():
        w, d, _ = tab[edge]
        tab[edge] = (w, d, dest)
    # q38,1 becomes the actual dec-selector read-back path.  The extra depth
    # and rightward step consume the overwritten bit and prior address bit.
    tab[38, 1] = (0, 1, D[pi[2] + 3])
    # q38,0 is shared with the former q86,0 branch, so move both inc-r1
    # contexts to the corresponding permuted physical slot.
    tab[38, 0] = (*tab[38, 0][:2], I[pi[1] + 2])
    # Delete q86 by redirecting all arrivals to q38.  Its outgoing rows are
    # intentionally unavailable in the candidate machine.
    for (q, b), (w, d, n) in list(tab.items()):
        if n == 86:
            tab[q, b] = (w, d, 38)
    tab.pop((86, 0))
    tab.pop((86, 1))
    return tab


def execute(tab, q, p, tape, stop, forced=False):
    tape = tape.copy()
    for _ in range(FUEL):
        if not forced and stop(q, p):
            return q, p, tape
        forced = False
        if (q, p) == (192, p) or q == 86 or not 0 <= p < 47:
            raise ValueError(("invalid", q, p))
        b = tape[p]
        w, d, n = tab[q, b]
        tape[p] = w
        p += d
        q = n
    raise ValueError(("fuel", q, p))


def check_interfaces(tab, pi):
    checked = 0
    for pc, instruction in enumerate(entries):
        if instruction is None:
            continue
        bits, op, args = instruction
        tape = frame(bits)
        q, p = START, CENTER
        try:
            if op == "inc" or op == "dec":
                q, p, tape = execute(tab, q, p, tape, lambda q, p: p == 0)
                chain = I if op == "inc" else D
                if q != chain[pi[args[0]] + 2] or tape[0] != 1:
                    return False, {"pc": pc, "stage": "selector", "got": [q, p, tape[0]],
                                   "want": [chain[pi[args[0]] + 2], 0, 1]}
                if op == "inc":
                    q, p, out = execute(tab, 117, 1, tape,
                                        lambda q, p: q == START and p == CENTER)
                    if out != frame(entries[args[1]][0]):
                        return False, {"pc": pc, "stage": "inc-return", "dest": args[1]}
                else:
                    q0, p0, out0 = execute(tab, 129, 1, tape,
                                           lambda q, p: q == START and p == CENTER)
                    q1, p1, out1 = execute(tab, 117, 1, tape,
                                           lambda q, p: q == START and p == CENTER)
                    if out0 != frame(entries[args[1]][0]):
                        return False, {"pc": pc, "stage": "dec-zero-return", "dest": args[1]}
                    if out1 != frame(entries[args[2]][0]):
                        return False, {"pc": pc, "stage": "dec-positive-return", "dest": args[2]}
            else:
                stop = ((lambda q, p: q == 192) if op == "halt" else
                        (lambda q, p: q == START and p == CENTER))
                q, p, out = execute(tab, q, p, tape, stop, forced=(op == "jump"))
                if op == "halt":
                    if q != 192:
                        return False, {"pc": pc, "stage": "halt", "got": q}
                elif out != frame(entries[args[0]][0]):
                    return False, {"pc": pc, "stage": "jump", "dest": args[0]}
        except (KeyError, ValueError) as exc:
            return False, {"pc": pc, "op": op, "args": args, "stage": "exception",
                           "error": str(exc)}
        checked += 1
    return True, {"checked": checked}


def scan_registers(tape, p, lo):
    """Parse the same left register frame as semantic_boot_frames.c."""
    bit = (lambda x: x in tape) if isinstance(tape, set) else (lambda x: tape[x])
    h = p - 1
    while h >= lo and bit(h):
        h -= 1
    if h - 1 < lo or bit(h - 1):
        return None
    padding = p - h - 1
    h -= 2
    regs = []
    for _ in range(9):
        end = h
        while h >= lo and bit(h):
            h -= 1
        if end == h:
            return None
        regs.append(end - h - 1)
        h -= 1
    while h >= lo:
        if bit(h):
            return None
        h -= 1
    return padding, tuple(regs)


def search_startup(tab, pi, steps=250_000):
    # Find the exact initial source code window for PC22, then replay its
    # decoder and parse the resulting unbounded register frame.  The initial
    # source register vector is (2,0,...,0); padding and right garbage remain
    # unconstrained by the same scanner as the upstream C.
    selector = D[pi[8] + 2]
    source_word = frame(entries[22][0])
    q, p, tape = 0, 0, set()
    lo = hi = p
    ones = 0
    for tick in range(steps + 1):
        if q == START and p - CENTER >= lo:
            left = p - CENTER
            word = [int(left + j in tape) for j in range(47)]
            if word == source_word:
                q1, p1, t1 = q, p, tape.copy()
                # The source decoder's head at cell 0 is 38 cells left of
                # its centered entry point.
                goal_p = p - CENTER
                for _ in range(FUEL):
                    if q1 == selector and p1 == goal_p:
                        parsed = scan_registers(t1, p1, lo)
                        if parsed is not None:
                            padding, regs = parsed
                            if regs == (2,) + (0,) * 8 and p1 in t1:
                                return {"tick": tick, "root_head": p,
                                        "selector_head": p1, "padding": padding,
                                        "registers": regs, "ones": ones,
                                        "leftmost": lo, "source_word": source_word,
                                        "replayed_word": sum(int(p1+j in t1) << j
                                                             for j in range(47))}
                        break
                    if q1 == 86 or not (goal_p <= p1 <= p + 8):
                        break
                    b1 = int(p1 in t1)
                    try:
                        w1, d1, n1 = tab[q1, b1]
                    except KeyError:
                        break
                    if w1:
                        t1.add(p1)
                    else:
                        t1.discard(p1)
                    p1 += d1
                    q1 = n1

        if tick == steps:
            break
        if q == 86:
            return None
        b = int(p in tape)
        try:
            w, d, n = tab[q, b]
        except KeyError:
            return None
        if w:
            tape.add(p)
        else:
            tape.discard(p)
        ones += w - b
        p += d
        q = n
        lo = min(lo, p)
        hi = max(hi, p)
    return None


def compact(tab):
    """Produce a 191-state machine, with halt state 191."""
    def ren(q):
        if q == 192:
            return 191
        return q - (q > 86)
    out = {}
    for (q, b), (w, d, n) in tab.items():
        if q == 86:
            continue
        out[ren(q), b] = (w, d, ren(n))
    assert len(out) == 191 * 2
    return out


def save(pi, tab, report):
    machine = compact(tab)
    stem = "zf192_regperm191_" + "".join(map(str, pi))
    (OUT / (stem + ".tm")).write_text("".join(
        f"{q} {b} {w} {'R' if d == 1 else 'L'} {n}\n"
        for q in range(191) for b in (0, 1)
        for w, d, n in [machine[q, b]]))
    (OUT / (stem + ".json")).write_text(json.dumps(report, indent=2) + "\n")


def main():
    results = []
    candidates = list(enumerate_permutations())
    print("direct selector rows", len(USES), "compatible permutations", len(candidates), flush=True)
    for index, (pi, targets) in enumerate(candidates):
        tab = candidate(pi, targets)
        ok, detail = check_interfaces(tab, pi)
        if not ok:
            results.append({"pi": pi, "interfaces": False, "failure": detail})
            continue
        startup = search_startup(tab, pi)
        report = {"pi": pi, "interface_check": detail, "startup": startup,
                  "redirects": [[q,b,n] for (q,b),n in sorted(targets.items())],
                  "special_38_1": [0, 1, D[pi[2] + 3]]}
        results.append({"pi": pi, "interfaces": True, "startup": startup})
        print(index, pi, "interfaces=ok", "startup=" + str(startup is not None), flush=True)
        if startup is not None:
            save(pi, tab, report)
            break
    (OUT / "zf192_regperm191_search.json").write_text(json.dumps(results, indent=2) + "\n")
    print("tested", len(results), "passing interfaces", sum(x["interfaces"] for x in results),
          "with startup", sum(x.get("startup") is not None for x in results), flush=True)


if __name__ == "__main__":
    main()
