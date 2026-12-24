# Small transversals from seven to ten edges

Javi Lopez · 24 December 2026 · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Builds and audit logs](https://github.com/Javilop/erdos-644-local-transversals/actions)

A partial answer to [Erdős problem 644](https://www.erdosproblems.com/644). Suppose that in a family of $k$-element sets every subfamily of **at most** $r$ sets can be met by two points. Write $f(k,r)$ for the largest possible minimum number of points needed to meet the whole family.

For every positive integer $k$ we obtain the following estimates.

| $r$ | Upper bound on $f(k,r)$ | Earlier coefficient | Decrease in coefficient | Section |
| --- | --- | --- | --- | --- |
| 7 | $\lceil73k/87\rceil+1$ | $157/187$ | $8/16269$ | 2 |
| 8 | $\lfloor34k/43\rfloor+2$ | $4/5$ | $2/215$ | 4 |
| 9 | $\lfloor33k/46\rfloor+2$ | $11/15$ | $11/690$ | 5 |
| 10 | $\lfloor101k/150\rfloor+2$ | $17/25$ | $1/150$ | 6 |

The table compares leading terms. The earlier bound $\lceil4k/5\rceil$ for $k\ge2$ can be better for small $k$. For families of at least $r$ members our convention is equivalent to testing exactly $r$ distinct members. If smaller families qualify vacuously, take the maximum of the bound and $r-1$.

**Both original questions remain open here.** The estimates leave a gap to $f(k,7)=(3/4+o(1))k$ and do not imply convergence of $f(k,r)/k$ for every fixed $r$.

## Full formal proofs for all four bounds

The [four theorems](formal/families/Extended.lean) start from the hypotheses on
the family itself. The ground set and family may be infinite. The
[expanded statements](formal/families/Audit.lean) spell out the predicates
for uniformity, the two-point condition on every subfamily of **at most**
the stated number of edges, and the final transversal. This includes the
case of uniformity zero.

The [proof guide](formal/families/Proof.md) covers the reductions, the
[separate nine-edge guide](formal/families/NineProof.md) gives the integral
matching argument, and the [audit index](formal/families/README.md)
lists the checks. The Lean proofs supply the combinatorial reductions for
all four coefficients in the paper. Both general questions in problem 644
remain open.

From the repository root with Lean 4.36.0 available, run

```sh
bash formal/families/ci/check.sh
```

## How to read the proof

In a counterexample every small set is avoided by a member of the family. For several chosen members with no point in common, cover their transversal pairs by a few small sets. Adding one member avoiding each set gives a contradiction as soon as the total number of members is at most $r$.

* For seven members, start with the intersection gap in Lemma 4. In Section 2.4 the second bin can initially omit a charge, because we only duplicate that charge if the first bin overflows. Lemmas 9–11 retain one useful reply even if the reverse test has an exceptional outcome. In Section 2.7 the gap limits the sum of two traces. If the nominal estimate for an individual trace exceeds its allowance, the opposite private part has size below 3 in units of $k/87$. The same gap then suffices for that individual trace.
* For eight and nine members, the three-member tests leave two classes. The fractional allocation in Section 4.2 transfers some points between bins before applying Hall's theorem. For nine members Section 5.1 uses four bins, one for each of four initial members of one class.
* For ten members, two unequal exclusions restrict the middle interval of possible intersections. Section 6.1 splits the remaining products along two diagonals. The rounding argument shared by the last three cases is in Section 3.

## Reproduction and scope

Use Python 3.10 or later with assertions enabled, Poppler and either Tectonic or pdfLaTeX. The Python scripts need only the standard library. Run from the repository root.

~~~sh
for script in checks/*.py; do python3 -IB "$script" || exit 1; done
bash checks/build.sh
~~~

For seven members, the [incidence checks](checks/check_seven.py) cover 462 ordered tests. A [second implementation](checks/final_seven.py) checks 144 unordered products and compares the three integer cut criteria with exact enumeration for 19,977 profiles up to $k=6$. The marking check applies to 12,499 of them. A [rational elimination script](checks/inequalities.py) checks 56 implications.

For eight to ten members, the checkers read the seven tables directly from the manuscript. They enumerate 57 vertices summed over the seven regions, verify all part sums and loads and test 230 mask pairs. Every table is tested again with a bad mask, a changed weight, a bad denominator and a missing vertex. The [negative controls](checks/mutations.py) require all 28 corrupted certificates to fail.

Use the official Lean 4.36.0 toolchain. With Elan, run the following command inside the formal directory so that the local toolchain file is selected.

~~~sh
cd formal
bash ci/check.sh
~~~

[Seven.lean](formal/Seven.lean) treats the gap, offset bounds, comparison branches, threshold choice and final integer cuts, given the hypotheses in the individual statements. [Spectrum.lean](formal/Spectrum.lean) handles the three gap deductions under a closure condition, the rounded sizes for the exclusions and inequalities for the last allocations. Its hypotheses on possible intersections are derived in the paper. Neither file takes an arbitrary hypergraph as input. The new development in [formal/families](formal/families) supplies these reductions and derives the hypotheses of the arithmetic lemmas.

The original arithmetic check compiles from source in a temporary directory, tests 18 fixed signatures, checks their axiom reports, verifies that 36 changed statements fail on the proof terms, and runs a fresh kernel replay including imports. Changing a signature tests that the supplied proof has the expected type. It does not show the altered proposition is false.

## Earlier work and credit

For seven members, the proof develops methods of [Keven Crick](https://doi.org/10.5281/zenodo.25382787) and [Fernando Moreno Ruiz](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/f68ffe4219ac92bb4cdc1deabe90e2499305ba25/refined.tex), including Moreno Ruiz's integer colour lemma. The [barrier of 115/137](https://doi.org/10.5281/zenodo.25560268) concerns Crick's specific linear programming system. The changed tests here give a coefficient smaller by $4/11919$. [Aarush Srivastava's candidate](https://github.com/cartiyoungercousin/erdos644/blob/830cb7f681918aaf6286f618e0945c13408e0620/notes/BOUND156977.md) with coefficient $156.977/187$ also observes that $m<y$ suffices for the trace gap. The present bound is lower by $5999/16269000$ in the leading term and independent of that candidate.

For eight to ten members, see [Crick's earlier estimates](https://doi.org/10.5281/zenodo.25379820) and [Moreno Ruiz on eight members](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds/blob/f68ffe4219ac92bb4cdc1deabe90e2499305ba25/eight.tex). The masks for the three pairwise intersections are adapted from [Crick's certificate records](https://github.com/Keven-Crick/erdos-644-property-r2-transversal-bounds/blob/1a6871aa5d39f2e15eac5d19aa6ec25c5fb94c09/repro/lean/Erdos644Restart.lean), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Sections 4.3, 5.2 and 6.2 identify the records, permutations and additional mask choices. The regions and weights have changed.

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the arguments, prepared the article, wrote the code and performed separate critical checks. No independent human verification is claimed.

Original software is [MIT licensed](LICENSE). The manuscript and original test data are under [CC BY 4.0](LICENSE-DATA).
