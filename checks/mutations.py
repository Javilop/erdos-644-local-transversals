"""Verify that bad masks, wrong totals and missing vertices are rejected."""
from fractions import Fraction
from pathlib import Path
import subprocess as sp
from sys import executable
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
paper = (here.parent/'paper.tex').read_text()
count = 0
with TemporaryDirectory() as td:
    path = Path(td)/'altered.tex'
    for name,n in [('eight',2), ('nine',2), ('ten',3)]:
        script = here/f'check_{name}.py'
        sp.run([executable,'-IB',str(script)],check=True,stdout=sp.DEVNULL)
        for i in range(1,n+1):
            start = paper.index('% BEGIN '+'I'*i+'\n',paper.index('% PART '+name+'\n'))
            end = paper.index('% END '+'I'*i+'\n',start)
            lines = paper[start:end].splitlines(keepends=True)
            a = next(j for j,r in enumerate(lines) if r.startswith('Masks'))
            b = next(j for j,r in enumerate(lines) if r[0].isdigit())
            for how in ('mask','weight','denominator','missing'):
                part = lines.copy()
                j,idx = (a,2) if how=='mask' else (b,(1 if how=='denominator' else 2))
                fields = part[j].split(' & ')
                vals = fields[idx].split(',')
                vals[0] = '0' if how=='mask' else str(int(vals[0])+1)
                fields[idx] = ','.join(vals)
                part[j] = '' if how=='missing' else ' & '.join(fields)
                path.write_text(paper[:start]+''.join(part)+paper[end:])
                run = sp.run([executable,'-IB',str(script),str(path)],capture_output=True,text=True)
                if run.returncode!=1 or not any(msg in run.stderr for msg in ('KeyError:', 'ValueError:')):
                    raise RuntimeError((name,i,how,run.stderr))
                count += 1
if count!=28:
    raise RuntimeError(count)
print('All',count,'corrupted certificates rejected.')
for old,new,diff in ((Fraction(4,5),Fraction(34,43),Fraction(2,215)),
                     (Fraction(11,15),Fraction(33,46),Fraction(11,690)),
                     (Fraction(17,25),Fraction(101,150),Fraction(1,150))):
    if old-new != diff:
        raise RuntimeError((old,new,diff))
print('All coefficient comparisons passed.')
