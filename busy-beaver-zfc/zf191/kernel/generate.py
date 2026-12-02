"""Generate closed Lean checks directly from the pinned source and machine."""
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import HERE as ARTIFACT, PERM, INC, DEC, read_sites, read_table, label

tab = read_table(ARTIFACT/'zf191.tm',191,'dda915a0231d1f13cadf1095c860c9f0064193c46cc787d7d42cab2bfef9360a')
packed = sum(((4*n+2*int(d==1)+w) << (12*i)) for i,(w,d,n) in enumerate(tab))
sites=read_sites()
expressions=[]
for pc,site in enumerate(sites):
    if site is None: continue
    w,op,*a=site
    if op=='jump':
        expr=f'jump t {w} {sites[a[0]][0]}'
    elif op=='halt':expr=f'stop t {w}'
    else:
        sel=label((INC if op=='inc' else DEC)[PERM[a[0]]+2])
        success=a[-1]
        zero='none' if op=='inc' else f'(some {sites[a[1]][0]})'
        expr=f'arithmetic t {w} {sel} {sites[success][0]} {zero}'
    expressions.append((pc,expr))
(HERE/'Table.lean').write_text(f'import Replay\nnamespace Replay191\ndef t : Nat := 0x{packed:x}\nend Replay191\n')

def write_chunk(path, expressions):
    text=['import Table','namespace Replay191','set_option maxHeartbeats 0','set_option maxRecDepth 20000']
    for j in range(0,len(expressions),8):
        block=expressions[j:j+8]
        text.extend([f'theorem pcs_{block[0][0]}_{block[-1][0]} : (',
                     ' &&\n'.join('  '+expr for _,expr in block)+') = true := by decide'])
    text.append('end Replay191')
    path.write_text('\n'.join(text)+'\n')

for j in range(0, len(expressions), 128):
    write_chunk(HERE / f'Range{j//128:02}.lean', expressions[j:j+128])
