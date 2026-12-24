# Nine local edges in Lean 4

**Theorem.** Let $H$ be any family of $k$-element sets. Suppose every
subfamily of at most nine edges admits a transversal of at most two points.
Then $H$ admits a transversal of at most $\lfloor33k/46\rfloor+2$ points.

[The proof in Lean](Nine.lean) · [Unfolded statement](Audit9.lean) · [Mathematical proof and explicit cuts](Proof.md)

This proves the $r=9$ bound from Section 5 of
[Small transversals from seven to ten edges](https://github.com/Javilop/erdos-644-local-transversals/blob/5f9fb43a731d079adad18db6ef1a30e9aee94c2e/paper.pdf).
It extends the arithmetic verification discussed in the
[EPAD review](https://erdosproblemaday.com/submission/jc9kus).
The other three bounds in that paper are outside this formalization.
This upper bound leaves the two original questions in
[Erdős problem 644](https://www.erdosproblems.com/644) unresolved.

## Statement and scope

The main declaration is `Nine.erdos644_r9`. In the following signature
`α` is any type in `Type` and `k` is a natural number.

```lean
theorem erdos644_r9 (H : (α → Prop) → Prop) (U : ∀ E, H E → Cardinality E k)
    (loc : Property9 H) :
    ∃ T : α → Prop, AtMost T (33*k/46 + 2) ∧ Transversal H T
```

Sets are predicates and finite cardinalities are witnessed by lists without
repetitions. `Property9` quantifies over all subfamilies with at most nine
distinct edges, including the empty subfamily. The ambient type and the
whole family may be infinite. The statement assumes neither decidable
membership nor decidable equality. [Audit9.lean](Audit9.lean) also checks
the proof against a statement with every custom predicate fully expanded.

The two assumptions are uniformity and the local transversal property.
The table exclusions, the spectrum condition and the matching lemma are all
proved in Lean.

| Step | Location |
| --- | --- |
| List representation, avoidance and cardinalities | [FiniteSets](FiniteSets.lean) |
| Witnesses for both caps and the ordered intersection profile | [BuildSpectrum](BuildSpectrum.lean) |
| The original arithmetic gap lemma | [Spectrum](../Spectrum.lean) |
| From pair-covering bins to forbidden profiles | [SixBins](SixBins.lean) |
| Integral cuts for both profile regions | [Loads](Loads.lean) |
| Actual slices and membership in six bins | [Bins](Bins.lean) |
| Part counts, all six orderings and `Nine.six_bins` | [Tables](Tables.lean) |
| Transitivity, two classes and five selected edges | [Classes](Classes.lean), [Four](Four.lean) |
| Integral capacitated matching and charge count | [Hall](Hall.lean), [Charges](Charges.lean) |
| Final four bins and the set formulation | [Bound](Bound.lean), [Nine](Nine.lean) |

The intermediate lemma `Nine.buildSpectrum` isolates the conditional
construction. `Nine.spectrum9` proves the same spectrum directly under
uniformity, the local property and the no-small-transversal assumption
expressed as avoidance. The final theorem discharges that last assumption
by contradiction.

### Differences from the paper

The six-bin step uses explicit affine cumulative cuts. The mask order makes
each bin change membership at most four times across all six lists, so
nearest-integer rounding adds at most two points to any load. The four-bin
step charges each vertex once per ordered pair of a containing edge and a
missing edge. This gives all the integral Hall inequalities at once. The
general fractional rounding lemma from the paper is unnecessary for this
proof. The [mathematical note](Proof.md) gives the coefficients, masks and
both arguments.

## Reproduce the check

Use the official Lean 4.36.0 toolchain, Bash and Python 3. No Mathlib, Lake
build, solver, external Python package or network access is needed once the
toolchain is installed. With a matching installation on `PATH` run

```sh
bash ci/check.sh
```

With Elan, run `elan toolchain install leanprover/lean4:v4.36.0` first
if the pinned toolchain is missing. The script stages source files in a
fresh directory, uses one Lean process at a time, treats warnings as errors,
and performs the following checks.

- It compiles 14 Lean modules, including the audit.
- It checks 10 fixed signatures and 17 axiom reports, allowing only
  `propext`, `Classical.choice` and `Quot.sound`.
- It verifies that all 20 altered signatures fail on their proof terms.
  This confirms sensitivity to the wording of the theorem. A failed
  type check alone says nothing about the truth of an altered claim.
- It replaces a slice of the first bin by a second copy of another slice.
  Both the size proof and a pair-containment proof must fail.
- It checks affine weights at the vertices in exact rational arithmetic,
  checks the mask incidences and counts the bit changes.
- It replays `Audit9` and its imports with `leanchecker -v --fresh Audit9`.

Logs go to `logs/` or `OUT_DIR`. The mathematical proof is independent of
the Python checks. They provide additional diagnostics for reviewers.
The [workflow](../../.github/workflows/check.yml) downloads the pinned
Linux release, verifies its SHA-256 digest and retains the logs. The audit
stages [Spectrum.lean](../Spectrum.lean) from the parent directory and checks
its SHA-256 digest before running the signature controls.

## Credit

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed this proof
adaptation, the Lean files, verification scripts and explanatory note.
A numerical linear program helped find the affine weights. All resulting
integer inequalities are proved in Lean. No independent human verification
of this new formalization is claimed.

[Spectrum.lean](../Spectrum.lean) is unchanged from
[revision 5f9fb43](https://github.com/Javilop/erdos-644-local-transversals/blob/5f9fb43a731d079adad18db6ef1a30e9aee94c2e/formal/Spectrum.lean).
The nine-edge argument and the two excluded regions are from that paper.
Keven Crick's [earlier bound](https://doi.org/10.5281/zenodo.25379820)
and [certificate records](https://github.com/Keven-Crick/erdos-644-property-r2-transversal-bounds/blob/1a6871aa5d39f2e15eac5d19aa6ec25c5fb94c09/repro/lean/Erdos644Restart.lean)
`cert_r9_t3` and `cert_r9_t5` supply the method and intersection masks,
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The private masks are reordered subsets of those in Section 5.2 of the
paper. The cumulative weights and charge proof here differ from the paper.

The original software is under [MIT](../../LICENSE). The explanatory material
and adapted certificate data are under [CC BY 4.0](../../LICENSE-DATA).
