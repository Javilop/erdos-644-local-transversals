# Four local transversal bounds in Lean 4

If every subfamily of **at most** $r$ edges of a $k$-uniform hypergraph
has a transversal of at most two points, the whole family has a transversal
within the bound shown below.

| $r$ | Upper bound | Lean declaration | Last construction |
| --- | --- | --- | --- |
| 7 | $\lceil73k/87\rceil+1$ | `LocalCover.r7` | [Three colours](SevenColour.lean) |
| 8 | $\lfloor34k/43\rfloor+2$ | `LocalCover.r8` | [Transfer between three bins](Eight.lean) |
| 9 | $\lfloor33k/46\rfloor+2$ | `LocalCover.r9` | [Four bins by integral matching](Bound.lean) |
| 10 | $\lfloor101k/150\rfloor+2$ | `LocalCover.r10` | [Two diagonal products](Ten.lean) |

[The four theorems](Extended.lean) · [Unfolded statements](Audit.lean) · [Proof guide](Proof.md) · [Detailed nine-edge argument](NineProof.md)

These are the four bounds of
[Small transversals from seven to ten edges](https://github.com/Javilop/erdos-644-local-transversals/blob/5f9fb43a731d079adad18db6ef1a30e9aee94c2e/paper.pdf),
Sections 2, 4, 5 and 6. This formalization supplies the combinatorial reductions
discussed in the [EPAD review](https://erdosproblemaday.com/submission/jc9kus).
It proves the bounds directly, including the existence of the auxiliary
configurations, the integer allocations and the contradictions with the
local hypotheses. The two questions in [Erdős problem 644](https://www.erdosproblems.com/644)
remain unresolved by these estimates.

## What the statements assume

The declaration for seven edges illustrates the common interface.

~~~lean
theorem r7 {α : Type} {k : Nat} (H : (α → Prop) → Prop)
    (uniform : ∀ E, H E → Cardinality E k) (local7 : Property 7 H) :
    ∃ T : α → Prop, AtMost T ((73*k+86)/87+1) ∧ Transversal H T
~~~

Sets are predicates. A finite cardinality is witnessed by a list without
repetitions that enumerates the set. [Family.lean](Family.lean) defines
`Property r H` by quantifying over all subfamilies with at most $r$ distinct
edges, including the empty subfamily. There is no assumption that the ground
type or the whole family is finite. No decidability assumption appears in the
statements. All four cover every natural number $k$. At $k=0$ the local
hypothesis rules out the empty edge, so the empty transversal suffices.

[Audit.lean](Audit.lean) type-checks all four proof terms against signatures
in which every custom predicate has been expanded. Their hypotheses are
exactly uniformity and the local two-point property. In particular no
spectrum, exclusion table, optimization certificate or numerical response
condition is an assumption on the family.

## Reproduce the verification

Use the official Lean 4.36.0 toolchain, Bash and Python 3.10 or later.
With Elan, install the pinned toolchain first if necessary.

~~~sh
elan toolchain install leanprover/lean4:v4.36.0
bash ci/check.sh
~~~

With the correct Lean already on `PATH` only the second command is needed.
The check runs offline. It needs no Mathlib, Lake build, numerical solver or
third-party Python package. It builds in a temporary directory, runs a single
Lean process at a time and treats warnings as errors.

* It compiles 55 Lean modules from source. It checks SHA-256 digests of the
  two unchanged arithmetic modules.
* It checks 14 fixed signatures and 66 axiom reports, admitting only
  `propext`, `Classical.choice` and `Quot.sound`.
* It requires 40 altered signatures to fail at their proof terms and a
  corrupted bin for each of the four cases to fail both a size proof and
  a pair-containment proof.
  These are sensitivity tests. Failure to type-check does not establish
  that an altered proposition is false.
* It independently checks the affine formulas at rational vertices,
  compares slice placements with the masks, checks every relevant mask
  pair and bounds the increase from rounding.
* It runs `leanchecker -v --fresh Audit` to replay the audit and its imports.

Logs go to `logs/` or `OUT_DIR`. The Python diagnostics do not enter the
Lean proofs. The [workflow](../../.github/workflows/check.yml) installs the pinned
Linux release by digest and retains the logs. The audit takes
[Seven.lean](../Seven.lean) and [Spectrum.lean](../Spectrum.lean) from
the parent directory and checks their digests before running the controls.

## Credit

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the proof
adaptations, Lean files, verification scripts and explanatory notes.
Numerical linear programming helped find the affine weights. Lean proves
the resulting integer inequalities for all inputs. No independent human
verification of this formalization is claimed.

[Seven.lean](../Seven.lean) and [Spectrum.lean](../Spectrum.lean) are unchanged
from [revision 5f9fb43](https://github.com/Javilop/erdos-644-local-transversals/tree/5f9fb43a731d079adad18db6ef1a30e9aee94c2e/formal).
The present development supplies the hypotheses of the arithmetic lemmas
used here and constructs the final covers. It also retains the earlier
nine-edge proof and its checks.

The seven-edge proof builds on [Keven Crick's four tests](https://doi.org/10.5281/zenodo.25382787),
[his comparison system](https://doi.org/10.5281/zenodo.25560268) and
[Fernando Moreno Ruiz's work](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/f68ffe4219ac92bb4cdc1deabe90e2499305ba25/refined.tex),
especially his choice of a triple, replies, integer colour lemma and threshold.
[Aarush Srivastava's candidate](https://github.com/cartiyoungercousin/erdos644/blob/830cb7f681918aaf6286f618e0945c13408e0620/notes/BOUND156977.md)
also uses the observation that the threshold need only be below the middle
intersection. The proof here follows Section 2 of the cited paper.

For eight to ten edges see [Crick's earlier estimates](https://doi.org/10.5281/zenodo.25379820)
and [Moreno Ruiz on eight edges](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/f68ffe4219ac92bb4cdc1deabe90e2499305ba25/eight.tex).
The intersection masks adapt [Crick's certificate records](https://github.com/Keven-Crick/erdos-644-property-r2-transversal-bounds/blob/1a6871aa5d39f2e15eac5d19aa6ec25c5fb94c09/repro/lean/Erdos644Restart.lean),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

| Edges | Records in region order |
| --- | --- |
| 8 | `cert_r8_t2`, `cert_r8_t0` |
| 9 | `cert_r9_t3`, `cert_r9_t5` |
| 10 | `cert_r10_t3`, `cert_r10_t5`, `cert_r10_t2` with indices 2 and 3 exchanged in the last record |

The regions and available private masks follow Sections 4.3, 5.2 and 6.2.
We select and reorder masks and supply new piecewise affine cuts and
integer rounding choices. Original software is under [MIT](../../LICENSE).
The explanatory material and adapted certificate data are under
[CC BY 4.0](../../LICENSE-DATA).
