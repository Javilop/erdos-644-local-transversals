# The nine-edge bound

A **transversal** meets every edge. Fix a positive integer $k$ and write
$b=\lfloor 33k/46\rfloor+2$. We prove that any family $H$ of $k$-element
sets has a transversal of size at most $b$ if every subfamily of at most
nine edges has one of size at most two. The family and its ground set can
both be infinite.

This is the nine-edge case of Javi Lopez's [Small transversals from seven
to ten edges](https://github.com/Javilop/erdos-644-local-transversals/blob/5f9fb43a731d079adad18db6ef1a30e9aee94c2e/paper.pdf),
Section 5. We give explicit integer assignments for the six bins and a direct
counting proof of the integral four-bin allocation. The [Lean source](Nine.lean)
includes both constructions.

## A contradiction from bins

Assume no transversal of size at most $b$ exists. Every set of size at most
$b$ then has an edge disjoint from it. Suppose $s$ specified edges have the
property that every pair meeting them lies entirely in at least one of
$9-s$ specified bins of size at most $b$. Choose an edge avoiding each bin.
A pair meeting all the resulting edges would lie in one bin and meet its
avoiding edge, which is impossible. Repetitions among chosen edges are harmless.
A singleton transversal can be written as a pair with equal entries.

## Six bins for three edges

Take three edges with no common point. Write $P_1,P_2,P_3$ for the pairwise
intersections in increasing order of their sizes $x,y,z$. Let $Q_i$ be the
private part of the edge opposite $P_i$. The sizes of these private parts are
$k-y-z,k-x-z,k-x-y$. Write $X=46x/k$, $Y=46y/k$, $Z=46z/k$.

We exclude each of the following regions.

| Region | Inequalities, in addition to $0\le X\le Y\le Z$ |
| --- | --- |
| I | $Y\le13$, $Z\le24$ |
| II | $Y\ge13$, $Z\le23$, $3Y+2Z\le100$ |

A pair hitting the three edges uses either two distinct intersection parts or
$P_i$ and $Q_i$ for some $i$. Use the following ordered lists of masks.
A set bit $j$, counted from the least significant bit starting at zero, puts
a point in bin $j$. For any two parts supporting a transversal, every mask
of one shares a bit with every mask of the other.

| Region | $P_1$ | $P_2$ | $P_3$ | $Q_1$ | $Q_2$ | $Q_3$ |
| --- | --- | --- | --- | --- | --- | --- |
| I | 50 | 28 | 10, 37 | 2, 16, 32 | 4, 16, 8 | 9, 3, 34, 6, 12 |
| II | 7, 35 | 44, 52 | 25, 26, 50 | 1 | 4, 32 | 3, 16, 40 |

The intersection masks come from Keven Crick's records
`cert_r9_t3` and `cert_r9_t5`. The private masks here form ordered
subsets of the choices in Section 5.2 of the paper. See [credits](README.md#credit).

### Integer sizes

Order each part arbitrarily. Its successive cuts divide this order into
slices receiving the listed masks. For a numerator $u$ and denominator $d$,
the cut is at $\lfloor(u+d/2)/d\rfloor$. The endpoints are zero and the full
size of the part. **All formulas below use unscaled counts** $x,y,z$.
A part with a single mask needs no internal cut.

For I the denominator is $276$.

| Part | Successive cut numerators |
| --- | --- |
| $P_3$ | $115z$ |
| $Q_1$ | $60k-115z$, $156k-276y-115z$ |
| $Q_2$ | $114k-161z$, $216k-276x-161z$ |
| $Q_3$ | $60k$, $114k$, $192k-276x$, $198k-276x$ |

For II the denominator is $920$. Use IIa for $2Y\le Z+13$ and IIb otherwise.

| Part | IIa | IIb |
| --- | --- | --- |
| $P_1$ | $637x$ | $512x$ |
| $P_2$ | $52k+736y$ | $10k+966z-391y$ |
| $P_3$ | $460y+598z-299k$, $460y+280z$ | $184y+736z-260k$, $1288y-368z$ |
| $Q_2$ | $634k-637x-736y-92z$ | $510k+138z-512x-713y$ |
| $Q_3$ | $39k+460y+322z-920x$, $546k+276y-920x-188z$ | $736y+184z-920x$, $670k+230z-920x-575y$ |

Before rounding, every cut lies between its neighbors and every bin has
load at most $33k/46$. These are linear inequalities. After scaling to $k=46$
one can check both lifts $X=0,Y$ of the following vertices in the $(Y,Z)$ plane.

| Region | Vertices |
| --- | --- |
| I | $(0,0),(0,24),(13,13),(13,24)$ |
| IIa | $(13,13),(13,23),(18,23)$ |
| IIb | $(13,13),(18,23),(20,20)$ |

Rounding preserves order. For any one bin, changing a cut changes the load
only if the corresponding bit differs between the two adjacent masks. Across
all six lists the numbers of such changes, in bin order, are $(2,4,3,4,4,4)$
for I and $(2,2,2,3,3,4)$ for II. Thus rounding adds at most $4/2=2$ to
each load. The loads are integers, so each is at most $b$.

The [independent arithmetic check](ci/affine.py) performs the rational vertex
and bit checks. [Loads.lean](Loads.lean) directly proves the integer claims
for all inputs. [Bins.lean](Bins.lean) partitions the lists and proves the
required incidences for every pair of slices. This supplies six bins for the
three initial edges and gives the contradiction in both regions.

## Constructing the spectrum

Continue to measure sizes in units of $k/46$. Given two edges $A,B$ with
intersection size $p$ in these units, take $q,r\in[0,46-p]$ with
$q+r=59-p$. Exclude $A\cap B$, the first $\lceil(46-p-q)k/46\rceil$
points of $A\setminus B$ and the first $\lceil(46-p-r)k/46\rceil$ of
$B\setminus A$. Their unrounded total is $33k/46$. A third edge avoiding
this set meets $A,B$ in sizes at most $q,r$ and the three edges have empty
common intersection. The two largest pairwise intersections are disjoint
subsets of one edge, so their sizes sum to at most 46.

[BuildSpectrum.lean](BuildSpectrum.lean) constructs these witnesses for
the integer and half-integer caps in the arithmetic lemma, with all sizes
multiplied by $k$. Thus `LocalPairs.Spectrum` holds for exactly the values
$46|A\cap B|$ realized by the family. The six-bin argument supplies the
excluded regions.

The original `gap9` argument now applies. For $19\le p\le21$, take
$q=19,r=40-p$. Then $Z\le21$ and $Y+Z\le40$, forcing I or II.
For $21<p\le23$ take $q=r=(59-p)/2$. Here $Z=p$ and
$3Y+2Z\le(177+p)/2\le100$, again impossible. For $13\le p<19$ the
same balanced choice makes both new intersections at most 23, hence less
than 19 by the preceding exclusions. Finally for $11\le p\le24$ the
balanced choice gives $Z\le24$ and $Y\le23$. We already ruled out
$13\le Y\le23$, so I applies. Every intersection is therefore smaller
than 11 or larger than 24.

## Two classes

Call edges **close** if their intersection is larger than 24 and **distant**
otherwise. There cannot be three pairwise distant edges. Their three
intersections together have size below 33. Choose an edge avoiding them.
The three traces in that edge are disjoint, so it is close to at most one
of the original edges. It and two edges distant from it contradict I.

To prove transitivity, suppose $X,Y$ and $Y,Z$ are close but $X,Z$ are
distant. Exclude $\lceil22k/46\rceil$ points of $X\cap Y$ and up to
$\lceil9k/46\rceil$ points of $Z\setminus Y$, taking all if fewer exist.
The total is at most $b$. An avoiding edge $D$ is distant from $X,Y$ and
therefore close to $Z$. Its intersection with $Z$ has size less than 11
inside $Y$ and at most 13 outside $Y$, a contradiction.

Choose an edge and then an edge avoiding $\lceil22k/46\rceil$ of its
points. They are distant and represent the two classes. Put $m=\lceil k/3\rceil$.
As $2m\le b$, one class cannot be hit by $m$ points. In this class choose
$B_1$ and then $B_2$ avoiding $m$ points of $B_1$. Their intersection
has at most $k-m\le2m$ points. Split it into two sets of size at most $m$
and choose $B_3,B_4$ in the same class avoiding the respective sets.
The four have no common point. Choose $A$ in the other class.

## Four bins for the last five edges

Let $V$ be the union of the four $B_i$, and $d=\lceil22k/46\rceil$.
For each point $v$ of $V$ a bin $i$ is eligible if $v\notin B_i$.
For every ordered pair $j,i$ such that $v\in B_j\setminus B_i$, charge
one unit to $i$. A point on $r$ edges makes $r(4-r)\ge3$ charges to
eligible bins. Each bin receives at most $3d$ charges since every
difference $B_j\setminus B_i$ has at most $d$ points. For any subset
of bins $S$, the points whose eligible bins all lie in $S$ therefore
number at most $d|S|$.

These are precisely the capacitated Hall inequalities, so we can assign
each point to an eligible bin with at most $d$ assignments per bin.
[Hall.lean](Hall.lean) proves this directly by removing one point.
For the remaining points call a set tight if its forced count equals its
capacity. Tight sets are closed under union by supermodularity of the forced
count and additivity of capacity. The union of tight sets cannot contain
all eligible bins of the removed point, by the original inequalities.
Choose an eligible bin outside this union. Its capacity is positive,
and decreasing it by one preserves all inequalities. Induction completes
the assignment.

Add $A\cap B_i$ to bin $i$. The resulting sizes are at most $b$ since
each trace has fewer than $11k/46$ points. Any pair hitting the five edges
can be written $(x,y)$ with $x\in A$. Since some $B_j$ misses $x$, we have
$y\in V$. If $y$ was assigned to $i$, it misses $B_i$ and hence
$x\in A\cap B_i$. Thus both are in bin $i$. The four avoiding edges and
the five original ones give the final contradiction.
