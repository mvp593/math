"""Compress the exact interface behaviors as a partial binary Mealy machine.

A context remembers up to k incoming physical rows. History resets at each
externally named interface. The single blank-start trace is also included.
A compatible closed partition gives a candidate transition table. The
converse only applies to this particular truncation of the histories.
"""
import argparse
import json
import random
from collections import Counter, defaultdict
from pathlib import Path

here = Path(__file__).resolve().parent
exec(compile((here / 'repair_locations.py').read_text().split('\nresults=[]')[0],
             str(here / 'repair_locations.py'), 'exec'))

def graph(depth):
    arithmetic = set(I + D + [79,96,118,111,125,124,134])
    named = arithmetic | {117,129,157,192}
    keys, edges, lookup = [], [], {}
    def vertex(q, hist=()):
        key = (q, () if q in named else hist)
        if key not in lookup:
            lookup[key] = len(keys)
            keys.append(key)
            edges.append([None, None])
        return lookup[key]
    def visit(i, bit):
        q, history = keys[i]
        w,d,n = rows[q,bit]
        h = history + (2*q + bit,)
        j = vertex(n, h[-depth:] if depth else ())
        e = (2*w + int(d == 1), j)
        assert edges[i][bit] in (None,e)
        edges[i][bit] = e
        return j
    for ((q,p,t,stop,_,forced), (eq,ep,et)) in tests:
        i = vertex(q)
        t = t.copy()
        while forced or not stop(q,p):
            forced = False
            b = t[p]
            i = visit(i,b)
            w,d,q = rows[q,b]
            t[p] = w
            p += d
        assert q in named and keys[i] == (q,())
        assert (q,p,t) == (eq,ep,et)
    q = p = 0
    ones = set()
    start = i = vertex(0)
    for _ in range(44181):
        b = int(p in ones)
        i = visit(i,b)
        w,d,q = rows[q,b]
        if w: ones.add(p)
        else: ones.discard(p)
        p += d
    assert (q,p,ones) == (157,-121,tape)
    for q in arithmetic:
        for b in range(2):
            i = visit(vertex(q),b)
            assert keys[i][0] in named
    for q in (117,129):
        assert visit(vertex(q),1) == vertex(q)
    anchors = {q:vertex(q) for q in named}
    return keys,edges,anchors,start

def conflict_closure(edges, anchors):
    size = len(edges)
    bad = [0]*size
    implications = defaultdict(list)
    named = set(anchors.values())
    halt = anchors[192]
    for i in range(size):
        for j in range(i):
            clash = halt in (i,j) or (i in named and j in named)
            waiting = []
            for a,b in zip(edges[i],edges[j]):
                if a is None or b is None: continue
                if a[0] != b[0]:
                    clash = True
                    break
                if a[1] != b[1]:
                    waiting.append(tuple(sorted((a[1],b[1]))))
            if clash: bad[i] |= 1<<j; bad[j] |= 1<<i
            else:
                for pair in waiting: implications[pair].append((j,i))
    todo = [p for p in implications if bad[p[0]] >> p[1] & 1]
    while todo:
        for i,j in implications.pop(todo.pop(),()):
            if bad[i] >> j & 1: continue
            bad[i] |= 1<<j; bad[j] |= 1<<i
            todo.append((i,j))
    return bad

def clique_search(bad, rounds, seed):
    rng = random.Random(seed)
    size = len(bad)
    best = []
    for _ in range(rounds):
        candidates = list(range(size))
        rng.shuffle(candidates)
        pool = (1<<size)-1
        clique = []
        while candidates:
            i = max(candidates, key=lambda v:(bad[v]&pool).bit_count()+rng.randrange(3))
            clique.append(i)
            pool &= bad[i]
            candidates = [j for j in candidates if pool>>j&1]
        if len(clique)>len(best):
            best = clique
    return best

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('depth',type=int)
    parser.add_argument('--rounds',type=int,default=50)
    args = parser.parse_args()
    keys,edges,anchors,start = graph(args.depth)
    print('vertices',len(keys),'degrees',sorted(Counter(sum(e is not None for e in r) for r in edges).items()),flush=True)
    bad = conflict_closure(edges,anchors)
    assert all(not (bad[i] >> j & 1) for i,(q,_) in enumerate(keys) for j,(r,_) in enumerate(keys) if q==r)
    clique = clique_search(bad,args.rounds,3001)
    assert all(bad[i]>>j&1 for ix,i in enumerate(clique) for j in clique[:ix])
    print('clique including halt',len(clique),'compatible pairs',sum(len(keys)-1-m.bit_count() for m in bad)//2,flush=True)
    obj = dict(keys=keys,edges=edges,anchors=anchors,start=start,
               bad=[hex(m) for m in bad],clique=clique)
    (here / f'context_mealy_{args.depth}.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
if __name__ == '__main__': main()
