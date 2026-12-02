#!/usr/bin/env python3
"""Trace all upstream verified decoder interfaces and startup; report row coverage.
Finite experiments only: they do not establish correctness of a new machine."""
from pathlib import Path
from collections import Counter, defaultdict
import re
root=Path(__file__).resolve().parent.parent/'upstream/ZF192'
rows={}
for l in (root/'data/zf192.tm').read_text().splitlines():
 q,b,w,d,n=l.split(); rows[int(q),int(b)]=(int(w),1 if d=='R' else -1,int(n))
s=(root/'ProofSources/ZF192/Machine/Decoder/SourceData.lean').read_text()
entries=[]
for h, instr in re.findall(r'\((0x[0-9a-f]+|0), (none|some \([^)]*\)|some \.halt)\)',s):
 n=int(h,0)
 if instr=='none': entries.append(None); continue
 bits=[int(x) for x in bin(n)[:1:-1]]; assert bits.pop()==1
 m=re.search(r'\.(inc|dec|jump|halt)(?: ([0-9 ]+))?',instr); assert m
 entries.append((bits,m[1],list(map(int,(m[2] or '').split()))))
assert len(entries)==3689,len(entries)
counts=Counter(); origin={}; tests=[]; hits=defaultdict(set); current_hits=set()
def step(q,pos,tape,label):
 b=tape[pos]; counts[q,b]+=1; origin.setdefault((q,b),label)
 current_hits.add((q,b))
 w,d,n=rows[q,b]; tape[pos]=w; return n,pos+d

def frame(bits):
 t=[1]*47;t[39]=t[46]=0
 for i,b in enumerate(bits): t[38-i]=1-b
 return t

def execute(q,pos,tape,stop,label,forced=False):
 current_hits.clear()
 original=(q,pos,tape.copy(),stop,label,forced)
 for i in range(300):
  if not forced and stop(q,pos):
   for hit in current_hits: hits[hit].add(len(tests))
   tests.append((original,(q,pos,tape.copy())))
   return q,pos
  forced=False
  assert 0<=pos<47,(label,q,pos)
  q,pos=step(q,pos,tape,label)
 raise ValueError(('fuel',label,q,pos))
I=[79,59,42,26,67,69,49,52,33,89,102]; D=[118,106,91,74,56,70,51,36,50,66,103]
for i,e in enumerate(entries):
 if e is None: continue
 bits,op,args=e; t=frame(bits)
 stop=(lambda q,p:p==0) if op in ('inc','dec') else (lambda q,p:q==157 and p==38) if op=='jump' else (lambda q,p:q==192)
 q,pos=execute(157,38,t,stop,('decode',i),True)
 if op in ('inc','dec'):
  assert q==({'inc':I,'dec':D}[op][args[0]+2]),(i,q,op,args)
  assert t[0]==1
  cases=[(117,args[1])] if op=='inc' else [(129,args[1]),(117,args[2])]
  for state,k in cases:
   tt=t.copy(); q1,p1=execute(state,1,tt,lambda q,p:q==157 and p==38,('return',i,state))
   assert tt==frame(entries[k][0]),(i,k)
 elif op=='jump': assert t==frame(entries[args[0]][0]),i
# startup, full 2-way tape
q=pos=0; tape=set()
for i in range(44181):
 b=int(pos in tape);counts[q,b]+=1; origin.setdefault((q,b),('startup',i))
 w,d,q=rows[q,b]
 if w:tape.add(pos)
 else:tape.discard(pos)
 pos+=d
assert (q,pos,len(tape))==(157,-121,186)
# all arithmetic protocol rows and selector rows, including variable-length scans.
for q in set(I+D+[79,96,118,111,125,124,134]):
 for b in (0,1):counts[q,b]+=1; origin.setdefault((q,b),('protocol',))
for q in (117,129): counts[q,1]+=1

import json
print('generated',len(tests),'interface tests',flush=True)
protected=set(I+D+[0,79,96,118,111,125,124,134,117,129,157,165])
seeds=[(1,-1,1,44181),(1,-1,8,44181),(1,-1,98,44183),(1,-1,109,44183),(1,-1,119,44181),(1,1,178,44183),(1,-1,186,44183),(1,1,186,44185),(1,-1,189,44181)]
def seed_used(seed):
 w,d,n,steps=seed;t={0};q=n;p=d;used=set()
 for z in range(steps-1):
  b=int(p in t);used.add((q,b));w1,d1,q=rows[q,b]
  if w1:t.add(p)
  else:t.discard(p)
  p+=d1
 assert (q,p,t)==(157,-121,tape)
 return used

def test(idx,changes,trace=False):
 (q,p,t,stop,label,forced),(eq,ep,et)=tests[idx];t=t.copy();visited=set()
 for z in range(300):
  if not forced and stop(q,p):break
  forced=False
  if not 0<=p<47 or q==192:return False,visited
  bit=t[p];visited.add((q,bit))
  w,d,q=changes.get((q,bit),rows[q,bit]);t[p]=w;p+=d
 else:return False,visited
 return (q,p,t)==(eq,ep,et),visited

results=[]
for seed in seeds:
 used=seed_used(seed); change=seed[:3]
 for initial in range(1,192):
  if initial in protected or (initial,0) in used:continue
  common=None;failed=[]
  for idx in hits[initial,0]:
   ok,visited=test(idx,{(initial,0):change})
   if not ok:
    eligible={x for x in visited if x[0] not in protected and x!=(initial,0)}
    common=eligible if common is None else common & eligible
    failed.append(idx)
    if not common:break
  if common:
   results.append((initial,list(change),sorted(common),failed))
print('candidate initial changes with a common second-row repair location:',len(results),flush=True)
results.sort(key=lambda x:(len(x[2]),len(x[3])))
for x in results[:30]:print(x[0],x[1],'locations',x[2],'failed',len(x[3]))
open('experiments/repair_locations.json','w').write(json.dumps(results)+'\n')
