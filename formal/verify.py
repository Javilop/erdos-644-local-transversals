"""Check 18 fixed signatures and their axiom reports, then perturb each twice."""
import re
from pathlib import Path
import subprocess as sp


def require(cond, message):
    if not cond:
        raise RuntimeError(message)


changes = {
    'query': (('y+z ≤ N', 'y+z < N'), ('2*x ≤ u', '2*x < u')),
    'gap8': (('p < 8*k', 'p < 7*k'), ('22*k < p', '23*k < p')),
    'gap9': (('p < 11*k', 'p < 10*k'), ('24*k < p', '25*k < p')),
    'gap10': (('65*k < p', '66*k < p'), ('p < 69*k', 'p < 68*k')),
    'round8': (('34*k/43+2','34*k/43+1'), ('a ≤ k-p','a < k-p')),
    'round9': (('33*k/46+2','33*k/46+1'), ('b ≤ k-p','b < k-p')),
    'round10': (('101*k/150+2','101*k/150+1'), ('a ≤ k-p','a < k-p')),
    'transfer8': (('q ≤ 34*k-b','q < 34*k-b'), ('43*k ≤ 44*k-b','44*k ≤ 44*k-b')),
    'standard8': (('43*k-b ≤ 26*k','43*k-b ≤ 25*k'), ('52*k+','51*k+')),
    'capacities9': (('u+22*k ≤ 33*k','u+22*k ≤ 32*k'), ('s ≤ 2*','s < 2*')),
    'diagonals10': (('12*x+3*y','12*x+4*y'), ('6*x+9*y','6*x+10*y')),
    'total10': (('4*(6*101*k)','4*(5*101*k)'), ('300*k+s+3*w','300*k+s+4*w')),
    'exclusion': (('p ≤ 28*k','p ≤ 27*k'), ('p < y','p ≤ y')),
    'offsets': (('15*X < 53*k','15*X < 52*k'), ('3*(X-2*Y) < 5*k','3*(X-2*Y) < 4*k')),
    'no4': (('2*R ≤ 31*k','2*R < 31*k'), ('2*R ≤ 31*k','2*R ≤ 30*k')),
    'choose': (('(31*k+X) eI t','(31*k+Y) eI t'), ('(31*k+Y) eG t','(31*k+X) eG t')),
    'finish': (('K-(qB+qE+U+V+Z) ≤ M','K-(qB+qE+U+V+Z) < M'), ('87*(V+Z) < y','87*(V+Z) < y-1')),
    'compare': (('2*eG < 3*k+Y','3*eG < 3*k+Y'), ('eI+eG < 2*','eI+eG < 3*')),
}
seven = Path('Seven.lean').read_text()
src = Path('Spectrum.lean').read_text()
require(set(re.findall(r'^theorem (\w+)', src+"\n"+seven, re.M)) == set(changes), 'theorem list changed')
audit = Path('Audit.lean').read_text().splitlines()
log = Path('audit.log').read_text()
checked = ['import Spectrum', 'import Seven', 'open LocalPairs Seven']
for name, tests in changes.items():
    ns = "Seven" if "theorem " + name + " " in seven else "LocalPairs"
    report = re.findall(r"^'" + ns + r"\." + name + r"' depends on axioms: \[([^\]]*)\]$", log, re.M)
    require(len(report) == 1, (name, report))
    require(set(report[0].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, report)
    rows = [s for s in audit if s.endswith(' := @' + ns + '.' + name)]
    require(len(rows) == 1, (name, rows))
    for before, after in tests:
        require(before in rows[0], (name, before))
        checked.append(rows[0].replace(before, after, 1))
print('Checked 18 axiom reports and 18 positive signatures.')
Path('Changed.lean').write_text('\n'.join(checked)+'\n')
res = sp.run(['lean', '-j1', 'Changed.lean'], stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
Path('changed.log').write_text(res.stdout)
require(res.returncode == 1, res.returncode)
locations = re.findall(r'^Changed.lean:(\d+):(\d+): error.*$', res.stdout, re.M)
require([int(a) for a,b in locations] == list(range(4,len(checked)+1)),res.stdout[:2200])
for a,b in locations:
    row = checked[int(a)-1]
    require(int(b) >= row.index(' := @'), (a,b,row))
require(res.stdout.lower().count('type mismatch') == 36, res.stdout[:1200])
print('All 36 altered signatures rejected on their proof terms.')
