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

check(sha256(Path('Seven.lean').read_bytes()).hexdigest() ==
      'c9cb6f82f716b323b014e3f8ca20470c8ec9fb9d9f1244efcffb6c226dc400bf',
      'The original seven-edge arithmetic source changed.')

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

def corrupt(source, label, old, new, size='using t0', pair='exact ⟨L0,'):
    src = Path(source + '.lean').read_text()
    check(src.count(old) == 1, (source, old))
    broken = src.replace(old, new)
    stem = 'Broken' + label
    errors = reject(stem, broken)
    sites = re.findall(rf'^{stem}\.lean:(\d+):\d+: error', errors, re.M)
    bad_rows = [broken.splitlines()[int(i)-1] for i in sites]
    check(any(size in s for s in bad_rows) and any(pair in s for s in bad_rows),
          (label, bad_rows, errors[:1000]))
    print(f'{label} failed both the load and the pair test after corrupting one bin.')


corrupt('SevenColour', 'Seven', 'let X := U.drop p ++ J ++ V.take q ++ L ++ R.take r',
        'let X := U.drop p ++ J ++ V.take q ++ J ++ R.take r', 'simp only [X,', 'grind (splits := 36)')
corrupt('EightBins', 'Eight', 'let L0 := X ++ Z1 ++ Z2 ++ A1 ++ C1',
        'let L0 := X ++ Z1 ++ Z1 ++ A1 ++ C1')
corrupt('Bins', 'Nine', 'let L0 := Z2 ++ C1 ++ C2', 'let L0 := Z2 ++ C1 ++ C1')
corrupt('TenBins', 'Ten', 'let L0 := X ++ Z1 ++ A1 ++ C1', 'let L0 := X ++ A1 ++ A1 ++ C1')

more = Path('Audit.lean').read_text()
names = re.findall(r'^#print axioms (\S+)$', more, re.M)
expected = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",
                      Path('additional.log').read_text(), re.M)
check(len(names) == 49 and names == [name for name, _ in expected], expected)
for name, axioms in expected:
    check(set(axioms.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'},
          (name, axioms))
print(f'Checked {len(expected)} additional axiom reports.')
terms = re.findall(r'^(example : .*? :=\n  @LocalCover\.r(\d+))$', more, re.S | re.M)
check([r for _,r in terms] == ['7','8','9','10'], terms)
rows = ['import Extended', 'open LocalCover Nine']
for contract, number in terms:
    n = int(number)
    row = ' '.join(contract.split())
    addend = 1 if n == 7 else 2
    numerator = {7: 73, 8: 34, 9: 33, 10: 101}[n]
    for old,new in [('A.length = k','A.length ≤ k'),
                    (f'{numerator}*k', f'{numerator-1}*k'),
                    (f'L.length ≤ {n}',f'L.length ≤ {n-1}'),
                    ('P.length ≤ 2','P.length ≤ 3'), (f' + {addend} ∧', f' + {addend-1} ∧')]:
        check(row.count(old) == 1, (number,old))
        rows.append(row.replace(old,new))
output = reject('ChangedFull', '\n'.join(rows)+'\n')
locations = re.findall(r'^ChangedFull.lean:(\d+):(\d+): error.*$', output, re.M)
check([int(r) for r, _ in locations] == list(range(3,len(rows)+1)),output[:2000])
for row, col in locations:
    check(int(col) >= rows[int(row)-1].index(' := @'), (row,col))
check(output.lower().count('type mismatch') == len(rows)-2, output[:2000])
print(f'All {len(rows)-2} altered set-level signatures failed at their proof terms.')
