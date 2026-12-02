from pathlib import Path
import re, hashlib
root = Path(__file__).resolve().parents[2]
src = root / 'upstream/ZF192/ProofSources/ZF192/Machine/Decoder/SourceData.lean'
s = src.read_text()
rows=[]
for raw, instr in re.findall(r'\((0x[0-9a-f]+|0), (none|some \([^)]*\)|some \.halt)\)',s):
    code=int(raw,0)
    if instr=='none':
        rows.append((0,4,0,0,0)); continue
    m=re.search(r'\.(inc|dec|jump|halt)(?: ([0-9 ]+))?',instr)
    assert m, (raw,instr)
    tag={'inc':0,'dec':1,'jump':2,'halt':3}[m[1]]
    args=list(map(int,(m[2] or '').split()))
    args += [0,0,0]
    rows.append((code,tag,*args[:3]))
assert len(rows)==3689 and sum(r[1]!=4 for r in rows)==3379
out=Path(__file__).with_name('Decoder191SourceData.lean')
with out.open('w') as f:
    f.write('import Lean\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace ZF191Decoder191\n\n')
    f.write('structure SourceEntry where\n  code : Nat\n  tag : Nat\n  a : Nat\n  b : Nat\n  c : Nat\n  deriving Repr, DecidableEq, Inhabited\n\n')
    f.write('structure PageStat where\n  slots : Nat\n  live : Nat\n  cases : Nat\n  deriving Repr, DecidableEq\n\n')
    f.write('/- Generated from upstream/ZF192/ProofSources/ZF192/Machine/Decoder/SourceData.lean.\n')
    f.write(f'   Source SHA-256: {hashlib.sha256(src.read_bytes()).hexdigest()}\n')
    f.write('   Each entry is (raw sentinel-coded address, operation tag, arg0, arg1, arg2).\n')
    f.write('   Tags: 0 inc, 1 dec, 2 jump, 3 halt, 4 vacant slot. -/\n')
    f.write('def sourcePages : Array (Array SourceEntry) := #[\n')
    for page, base in enumerate(range(0, len(rows), 64)):
        f.write('  #[\n')
        chunk=rows[base:base+64]
        for j,row in enumerate(chunk):
            vals=[]
            for k,x in enumerate(row): vals.append(('0x'+format(x,'x')) if k==0 and x>9 else str(x))
            f.write('    ⟨'+', '.join(vals)+'⟩'+(',' if j+1<len(chunk) else '')+'\n')
        f.write('  ]'+(',' if base+64<len(rows) else '')+'\n')
    f.write(']\n\n')
    f.write('def sourcePageStats : Array PageStat := #[\n')
    for base in range(0, len(rows), 64):
        page=rows[base:base+64]
        live=sum(r[1] != 4 for r in page)
        cases=sum(0 if r[1] == 4 else 2 if r[1] == 0 else 3 if r[1] == 1 else 1 for r in page)
        f.write(f'  ⟨{len(page)}, {live}, {cases}⟩'+(',' if base+64<len(rows) else '')+'\n')
    f.write(']\n\n')
    f.write('end ZF191Decoder191\n')
print(out, 'rows',len(rows),'live',sum(r[1]!=4 for r in rows),'bytes',out.stat().st_size)
