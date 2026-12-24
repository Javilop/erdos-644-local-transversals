"""Audit the proof dependencies and reject changed contracts and a broken bin."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess as sp


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def reject(stem, source):
    file = Path(stem + '.lean')
    file.write_text(source)
    result = sp.run(['lean', '-j1', '-DautoImplicit=false', str(file)],
                    stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    Path(stem + '.log').write_text(result.stdout)
    check(result.returncode == 1, (stem, result.returncode, result.stdout[:1000]))
    return result.stdout


check(sha256(Path('Spectrum.lean').read_bytes()).hexdigest() ==
      '984d404e14550676d0ffe01b2e98284dbd4d3c5faee05d33647cb624e5f4f833',
      'The original spectrum source changed.')

mutations = {
    'erdos644_r9': [('A.length = k', 'A.length ≤ k'), ('L.length ≤ 9', 'L.length ≤ 8'),
                    ('P.length ≤ 2', 'P.length ≤ 3'), ('33*k/46 + 2', '33*k/46 + 1')],
    'bound9': [('33*k', '32*k'), ('46 + 2', '47 + 2')],
    'spectrum9': [('z ≤ 24*k', 'z < 24*k'), ('100*k', '99*k'),
                  ('46 * ov A B', '45 * ov A B')],
    'buildSpectrum': [('46*k', '47*k'), ('33*k', '32*k')],
    'six_bins': [('bins.length ≤ 6', 'bins.length ≤ 5'), ('33*k/46 + 2', '33*k/46 + 1')],
    'no_bin_cover': [('bins.length ≤ 9', 'bins.length ≤ 10')],
    'close_trans': [('24*k <', '25*k <')],
    'four_edges': [('< 11*k', '< 10*k'), ('x ∉ B i', 'x ∈ B i')],
    'assign': [('length ≤ c i', 'length < c i')],
    'hall_four': [('22*k', '21*k'), ('+45', '+44')],
}
audit = Path('Audit9.lean').read_text()
contracts = re.findall(r'^(example : .*? :=\n  @Nine\.(\w+))$', audit, re.S | re.M)
check([name for _, name in contracts] == list(mutations), 'Unexpected contract list')
expected = ['Nine.' + name for name in mutations] + [
    'Nine.weightsI', 'Nine.weightsIIa', 'Nine.weightsIIb', 'Nine.placeI', 'Nine.placeII',
    'LocalPairs.gap9', 'LocalPairs.round9']
reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",
                     Path('audit.log').read_text(), re.M)
check([name for name, _ in reports] == expected, reports)
for name, axioms in reports:
    check(set(axioms.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'},
          (name, axioms))
print(f'Checked {len(reports)} axiom reports and {len(contracts)} positive signatures.')

rows = ['import Nine', 'open Nine LocalPairs']
for contract, name in contracts:
    row = ' '.join(contract.split())
    for old, new in mutations[name]:
        check(row.count(old) == 1, (name, old))
        rows.append(row.replace(old, new))
output = reject('Changed', '\n'.join(rows) + '\n')
locations = re.findall(r'^Changed.lean:(\d+):(\d+): error.*$', output, re.M)
check([int(r) for r, _ in locations] == list(range(3, len(rows) + 1)), output[:2000])
for row, col in locations:
    check(int(col) >= rows[int(row)-1].index(' := @'), (row, col))
check(output.lower().count('type mismatch') == len(rows) - 2, output[:2000])
print(f'All {len(rows)-2} altered signatures were rejected at the proof terms.')

src = Path('Bins.lean').read_text()
old = 'let L0 := Z2 ++ C1 ++ C2'
check(src.count(old) == 1, 'Expected one original first bin')
broken = src.replace(old, 'let L0 := Z2 ++ C1 ++ C1')
errors = reject('BrokenBins', broken)
# Replacing the slice C2 by another copy of C1 must break both a load and a pair.
sites = [int(x) for x in re.findall(r'^BrokenBins.lean:(\d+):\d+: error', errors, re.M)]
bad_rows = [broken.splitlines()[i-1] for i in sites]
check(any('using t0' in s for s in bad_rows) and
      any('exact ⟨L0,' in s for s in bad_rows), (bad_rows, errors[:1000]))
print('The corrupted bin broke both its size proof and its pair-containment proof.')
