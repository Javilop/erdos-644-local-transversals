# From set families to integer allocations

This guide follows the [paper](https://github.com/Javilop/erdos-644-local-transversals/blob/5f9fb43a731d079adad18db6ef1a30e9aee94c2e/paper.pdf)
and identifies the changes made for [the four Lean proofs](Extended.lean).
The [detailed nine-edge note](NineProof.md) gives a self-contained argument
for that case. The [credits](README.md#credit) identify the sources of the
local tests, colour lemma and masks.

## The common reduction

Let $M$ be the claimed bound. If there is no transversal of size at most
$M$, every set of size at most $M$ has a disjoint edge. We call such an
edge a reply to the set. Suppose $s$ edges have been chosen and every
pair hitting them lies entirely inside one of $r-s$ bins, each containing
at most $M$ points. Add a reply to each bin. Any pair hitting all these
edges lies in a bin and must miss that bin's reply. This contradicts
the local hypothesis.

[Family.lean](Family.lean) proves this argument for lists of edges.
The list may repeat an edge. Its support is still a subfamily with at
most $r$ distinct edges. A one-point transversal gives a repeated pair.
Local pairs are used only for nonempty lists, so no inhabitant of the
ambient type is needed. A list representing a bin may repeat points
because its length is an upper bound on the size of its support.

## Seven edges

The budget is $M=\lceil73k/87\rceil+1$. For the next three paragraphs,
measure sizes in units of $k/87$. We call a triple good when its common
intersection is empty. The pairwise intersections are its doubles.

**Selecting a triple.** [Pooled](Pooled.lean) partitions a good triple's
union into three groups, each missing one of its edges. Bisect each group.
The four even-parity choices of one half from each group cover every pair
from distinct groups. Consequently the union has at least $2M-1$ actual
points and the sum of the three normalized doubles is below $115$.
[SevenStar](SevenStar.lean) gives a second four-bin test. If the three
doubles $x,y,z$ are at most $59$ then

$$
x+y+z<73+(2x-59)_++(2y-59)_++(2z-59)_+ .
$$

[SevenRules](SevenRules.lean) constructs the integer splits for nine
four-edge tests. [SevenBox](SevenBox.lean) checks their use when the
fourth edge misses two doubles. Together with balanced replies,
[SevenOrder](SevenOrder.lean), [SevenMiddle](SevenMiddle.lean),
[SevenBounded](SevenBounded.lean) and [SevenMinimum](SevenMinimum.lean)
give a good triple $B,C,E$ with doubles
$x=|BE|\ge y=|BC|\ge z=|CE|$, where juxtaposition denotes intersection.
First minimize the maximum double and then the middle one to establish
that the largest can be kept at most $118/3$. Within this bound minimize
the middle and break ties by the maximum. All minima are taken over sets
of realized natural numbers. The selected triple has $2x+y\le101$,
$z+45<x+y$, and $y>59/2$. Every pair of edges with intersection smaller
than $y$ has intersection at most $28$.

**Actual replies.** [SevenFirst](SevenFirst.lean) constructs $G$ and
the opposite reply $I$. The positive remainder $x<14+z$ gives $y>31$.
[SevenSecond](SevenSecond.lean) extends prescribed traces to the required
integer sizes and constructs $F$. [SevenTests](SevenTests.lean) proves
the three load tests on these replies. [SevenData](SevenData.lean)
extracts their inequalities. [SevenOrientation](SevenOrientation.lean)
uses a further avoiding edge to control the two orientations.
[SevenCharge](SevenCharge.lean) proves the two-bin charge and three-bin
pivot tests. In the first test, the second bin initially omits the trace
$CEG$. If all the movable points fit the first bin, there is already
a contradiction. Otherwise add $CEG$ to the second bin and split those
points. Either the new bin already overflows or the total load forces
the claimed strict inequality.

**Choosing a witness.** [SevenRows](SevenRows.lean) constructs a witness
edge even when a row ends in an exceptional numerical alternative.
[SevenNumbers](SevenNumbers.lean) verifies that all three queries fit.
[SevenCompare](SevenCompare.lean) derives the case alternatives and
uses the comparison and threshold lemmas of [Seven.lean](../Seven.lean).
[SevenWitness](SevenWitness.lean) retains one actual good triple,
renamed $B,E,W$, with $x_0=|BE|$ in $[y,35]$. Put
$\epsilon=115-x_0-|BW|-|EW|$. For some threshold $m$ we have

$$
0<\epsilon<3,\qquad
\max\{28+x_0+\epsilon,\,56+4\epsilon\}\le 2m<2y .
$$

Lean records twice the threshold scaled by $k$, so this step uses integers.

**Last reply and colours.** Return to actual point counts. Write $q_B,q_E,q_W$
for the private sizes of $B,E,W$ and $K$ for their union size.
[SevenFinal](SevenFinal.lean) applies `Seven.finish` to leave $U,V,Z$
points in $BE,EW,BW$ respectively. Query the remaining points of those
doubles and the private part of $W$. The reply $A$ has traces $i,j,l$
on the doubles. The inequality $V+Z<|BC|$ in the original coordinates
gives $87(j+l)\le28k$ by the intersection gap. This discharges the last
hypothesis needed for the seven cut inequalities.

[SevenSupply](SevenSupply.lean) and [SevenColour](SevenColour.lean)
implement the needed instance of Moreno Ruiz's colour lemma. Mark all
points of $A$ in the triple and also every private point of $B,E$.
The private points of $W$ are unmarked. Order the colours by the
opposite edge $W,B,E$. Let $\lambda=K-2M$. Each colour must have at least
$\lambda$ more unmarked than marked points. Its deficit before allocating
private supplies is the positive part of the corresponding entry of

$$
(\lambda-|BE|+2i+q_B+q_E,\quad
 \lambda-|EW|+2j+q_E,\quad
 \lambda-|BW|+2l+q_B).
$$

Call these deficits $D_1,D_2,D_3$. The seven cuts imply
$D_1\le q_B+q_E$, $D_2\le q_W+q_E$, $D_3\le q_W+q_B$ and
$D_1+D_2+D_3\le q_W+q_B+q_E$. Use the following whole numbers.

$$
r=\min(q_W,D_2,q_W+q_B-D_3),\quad
s=(D_3+r-q_W)_+,\quad t=(D_2-r)_+ .
$$

Send $r$ private points of $W$ to colour 2 and the rest to colour 3.
Send $s$ private points of $B$ and $t$ private points of $E$ to colour 1.
Their remaining points go to colours 3 and 2, respectively. The three
increases from the base differences are $q_B+q_E-s-t$, $r+t$, $q_W-r+s$,
which cover the deficits. For each resulting difference $D$ mark
$\lfloor(D-\lambda)/2\rfloor$ additional unmarked points. This is feasible
since $\lambda\ge-1$. The final differences are $\lambda+e_i$ with
$e_i\in\{0,1\}$. Their sum has parity $K$, so $\sum e_i$ is even.

An unmarked point goes in its own bin and a marked point in both others.
Any pair meeting all four edges uses different colours and contains a mark.
It lies in a bin whose load is at most $M$, since each load is
$M+e_i-\frac12\sum e_j$. The three replies to these bins contradict the
seven-edge hypothesis.

## Integer certificates for eight, nine and ten edges

Write $N=43,46,150$ respectively, with corresponding numerators $c=34,33,101$.
Here $M=\lfloor ck/N\rfloor+2$. Normalize sizes by $k/N$. The pairwise
intersections of a good triple, in increasing size order, are $P_1,P_2,P_3$
with sizes $x,y,z$. Let $Q_i$ be the private part opposite $P_i$. Every
hitting pair lies in $P_i,P_j$ for distinct indices or in $P_i,Q_i$.
A mask assigns a slice to the bins indicated by its set bits starting at
bit zero. In each region, all possible choices of masks on a relevant pair
of parts share a bit.

| Case | $P_1$ | $P_2$ | $P_3$ | $Q_1$ | $Q_2$ | $Q_3$ |
| --- | --- | --- | --- | --- | --- | --- |
| 8 I | 17 | 22,28 | 11,13 | 1,16 | 4,16 | 1,8,6 |
| 8 II | 21,24 | 9,21 | 14,26 | 16 | 1 | 2,8 |
| 9 I | 50 | 28 | 10,37 | 2,16,32 | 4,16,8 | 9,3,34,6,12 |
| 9 II | 7,35 | 44,52 | 25,26,50 | 1 | 4,32 | 3,16,40 |
| 10 I | 11 | 38 | 49,76 | 1,2,8 | 2,4 | 9,80,36 |
| 10 II | 81,104 | 13,35 | 26,100 | 48,64 | 1,6,36 | 12,20,72,80 |
| 10 III | 7 | 58,106 | 28,81 | 1,4 | 2,32,8 | 5,16,72 |

The regions are `bad8`, `bad9` and `bad10` in [Spectrum](../Spectrum.lean).
Each part has an arbitrary fixed order. The proofs prescribe successive
cumulative cuts in this order using affine functions of the three
unscaled intersection counts and $k$. Each formula is given as the
difference of two nonnegative expressions divided by a fixed denominator.
A left branch includes equality, and a right branch is its complement.

| Case | Cells in region order | Integer inequalities | Pair containment |
| --- | --- | --- | --- |
| 8 | 5, 2 | [EightLoads](EightLoads.lean) | [EightBins](EightBins.lean) |
| 9 | 1, 2 | [Loads](Loads.lean) | [Bins](Bins.lean) |
| 10 | 3, 5, 1 | [TenLoads](TenLoads.lean) | [TenBins](TenBins.lean) |

Before rounding the cuts are ordered and each load is at most $ck/N$.
Rounding a cut affects a bin only if its bit changes between adjacent
masks. Except in 10 II we round to nearest with ties upward, with at most
four such changes per bin. In 10 II the nine successive internal cuts in
the displayed part order use ceiling, floor, floor, floor, ceiling, ceiling,
ceiling, ceiling, ceiling. All cuts within each part use the same direction.
For any bin only two cuts can contribute positive error, each by less than
one. Thus all integer loads are at most $M$. The [rational check](ci/affine.py)
recovers the formulas from the sources and checks them at the vertices
of every cell. Lean independently proves the rounded inequalities and
constructs every slice.

[BuildSpectrum](BuildSpectrum.lean) and [MoreSpectrum](MoreSpectrum.lean)
construct the caps in the arithmetic gap lemmas. Given a pair with
intersection size $p$, avoid that intersection and prefixes of the two
differences so the two new intersections obey their prescribed caps.
Rounding the prefix lengths upward costs less than two additional points.
The reply gives a good triple. Its ordered profile avoids all the regions
above by the bin tests. This proves closure for the spectrum of actual
intersections. The three arithmetic lemmas give the following possibilities.

| Edges | Possible pairwise intersection sizes |
| --- | --- |
| 8 | $p<8$ or $p>22$ |
| 9 | $p<11$ or $p>24$ |
| 10 | $p<11$, $65<p<69$ or $p>101$ |

## Eight edges

Call two edges close when their intersection has size above $22$ in units
of $k/43$. [EightClasses](EightClasses.lean) rules out three pairwise
distant edges by querying their pairwise intersections. The three traces
on the reply are disjoint, so it is distant from two of them. These two
and the reply form an excluded profile. If $X,Y$ and $Y,Z$ are close but
$X,Z$ are distant, avoid $21$ units of $XY$ and up to $7$ of $Z\setminus Y$,
rounding upward. The reply is distant from both $X,Y$, hence close to $Z$.
Its trace on $Z$ has size below $8$ in $Y$ and at most $14$ outside, a
contradiction. The two classes together require more than $M$ points.

Use actual counts from now on. One class has no transversal of size
$m=\lceil17k/43\rceil$, since $2m\le M$. Take $A$ in the other class.
[EightFour](EightFour.lean) chooses $X,Y$ in the hard class minimizing
$b=|XY|$, with $22k<43b\le26k$. Put $P=XY$. Choose $Z,W$ in that class
avoiding the first and last $m$ points of $P$, respectively. These prefixes
and suffixes cover $P$ and their overlap gives at least $2m-b$ points of
$S=P\setminus(Z\cup W)$. Put $V=(X\cup Y\cup Z\cup W)\setminus P$.
Each of $Z,W$ contributes at most $k-b-m$ points outside $X\cup Y$,
using minimality of $b$ and its overlap of at most $b-m$ with $P$.
Hence $|V|\le4k-4b-2m$.

Let $D=AZ\setminus(W\cup P)$ and $q=(b+|AW|+|D|-M)_+$. Take $q$ points
$T$ from $S$. Start the three bins with

$$
AX\cup T\cup I,\qquad AY,\qquad (P\setminus T)\cup AW\cup D ,
$$

where $I=AZW$ if $q>0$ and $I$ is empty otherwise.
[EightSplit](EightSplit.lean) verifies $q\le2m-b$, the third bin's
capacity, room for $k-b$ more points in each of the first two bins, and
joint room for $V\setminus D$. Place the remaining points of $Y$ in the
first, those of $X$ in the second, and distribute the rest freely.

For a hitting pair $(a,v)$ with $a\in A$, if $v\in T$ then $a\in I$.
If $v\in P\setminus T$, the other point lies in $AZ$ or $AW$ and is
in the third bin. If $v\in D$, the other point lies in $AW$. In all
remaining cases $v\in V\setminus D$ because the four edges have no
common point. Each placement misses the corresponding edge $X$ or $Y$,
so the bin also contains $a$. [Eight](Eight.lean) concludes by avoidance.

## Nine edges

The [nine-edge argument](NineProof.md) details the spectrum, two classes
and four-bin assignment. Each point of the union of four edges with empty
common intersection makes at least three charges, one for each ordered
pair of a containing edge and a missing edge. Every bin receives at most
$3\lceil22k/46\rceil$ charges. This proves all the capacitated Hall
inequalities. [Hall](Hall.lean) and [Charges](Charges.lean) supply the
integral assignment.

## Ten edges

In units of $k/150$, [TenEdges](TenEdges.lean) first obtains $A,B$ with
intersection below $11$. A balanced query produces $C$ missing $AB$.
The profile tests and gap put both $AC,BC$ strictly between $65$ and $69$.
Avoid $AB$ and $85$ units of $C$, rounding upward, to obtain $D$.
The gap gives $|CD|<11$. The bound $|AD|\le |CD|+|A\setminus C|<96$
and the gap give $|AD|<69$, and likewise $|BD|<69$.

For each of the following products make a group of three bins.

$$
(AC)\times((B\setminus C)D),\qquad
((A\setminus C)D)\times(BC).
$$

Write the two factors as $X,Y$ and set $W=CD$. Include $W$ in all
three bins. Put all $X$ in the first bin and split another copy in halves
between the other two. Put up to $\lceil20k/150\rceil$ points of $Y$ in
the first bin and all remaining points in each of the other two.
This covers $X\times Y$. Each load fits, and the total length for the
group is at most $|X|+|Y|+151k/150$ in actual point counts.
Add $A\setminus(C\cup D)$ and $B\setminus(C\cup D)$ wherever there is room.
The total mass is at most $602k/150$ against six capacities of at least
$101k/150$ each. [Fill](Fill.lean) provides the integer placement.

A pair meeting $C,D$ on a common point of $W$ is covered because its other
point must meet $A$ or $B$ and belongs to some bin. Otherwise the two
points meet $C,D$ separately. Neither can meet both $A,B$, so this pair
belongs to one of the two products. [Ten](Ten.lean) concludes the proof.
