/-!
Numerical deductions for the case of seven edges.
A normalized size u is represented by the integer k*u, so a full
edge has size 87*k. The triples, their local tests and the existence
of the comparison rows are hypotheses. The last theorem converts
back to actual point counts for the rounding and three cut tests.
-/
namespace Seven

/-- Balanced queries in the range from 28 to the least middle entry y.
The first disjunction expresses that the middle is at least y.
The second restriction is the two-large-doubles test, since three
large doubles cannot have sum at most 101. -/
def Closure (k y : Int) (s : Int → Prop) : Prop :=
  ∀ p, s p → 28*k < p → p ≤ y →
  ∃ a b, 2*a+p ≤ 101*k ∧ 2*b+p ≤ 101*k ∧
   ((y ≤ a ∧ y ≤ b) ∨ (y ≤ p ∧ (y ≤ a ∨ y ≤ b))) ∧
   (y ≤ a ∧ y ≤ b → p+45*k < a+b)

theorem exclusion {k y : Int} {s : Int → Prop} (h : Closure k y s) :
    ∀ p, s p → p < y → p ≤ 28*k := by
  intro p hp hpy
  by_cases hlt : 28*k < p
  · obtain ⟨a,b,ha,hb,hm,cut⟩ := h p hp hlt (by omega)
    have := cut (by omega)
    omega
  · omega

/-- Three alternatives from A or the two cases of B in the corollary
to the second-reply estimates. -/
theorem offsets (k X Y w R : Int) (hw : 0 < w ∧ w < Y) (hR : 0 ≤ R)
    (hr : 2*X+Y ≤ 8*k)
    (hab : 3*k+w < 3*Y ∨ X+3*k+4*w+R < 7*Y ∨ 3*X < 5*k+3*Y-3*w) :
    15*X < 53*k ∧ 3*(X-2*Y) < 5*k ∧
      (3*k < X → k ≤ Y ∨ R < 7*Y-X-3*k-4*w) := by
  omega

/-- Only the inequalities needed from the three F branches.
The first branch includes both possibilities for the extra amount. -/
def Cases (k X Y w R S : Int) : Prop :=
  (R < 5*k-3*X+3*Y-4*w ∨ R < 2*k-3*X+5*Y-3*w) ∨
    S < 2*k+X+Y-5*w ∨ R+S < -3*k+3*X+4*Y-5*w

/-- G4 is incompatible with the alternatives for row I. -/
theorem no4 (k X Y w R S : Int)
    (hy : 0 < w ∧ w < Y ∧ Y ≤ X)
    (hx : 2*X+Y ≤ 8*k ∧ 15*X < 53*k)
    (hr : R < -X+6*Y-3*w)
    (hI : 31*k-4*X < 2*S ∨ 0 < -3*k+4*Y-2*X-2*w+S-R ∨ 3*k < X)
    (hF : Cases k X Y w R S) :
    2*R ≤ 31*k-2*X-2*Y := by
  unfold Cases at hF
  omega

set_option maxHeartbeats 2400000 in
/-- The two comparison rows. The last two disjuncts of hI are
the exceptional fourth and first tests, respectively. -/
theorem compare (k X Y w C R S eG eI : Int)
    (hy : 0 < w ∧ w < Y ∧ Y ≤ X)
    (hx : 2*X+Y ≤ 8*k ∧ 15*X < 53*k ∧ 3*(X-2*Y) < 5*k)
    (hc : C ≤ R ∧ C ≤ 8*k-2*X-Y)
    (hr : R < -X+6*Y-3*w)
    (hr' : 3*k < X → k ≤ Y ∨ R < 7*Y-X-3*k-4*w)
    (hG : eG < -3*k+4*X-2*Y-2*w+max C (R-3*k)-S)
    (hI : eI < -3*k+4*Y-2*X-2*w+S-R ∨ 31*k-4*X < 2*S ∨
      (3*k < X ∧ -5*k+3*X+2*Y-w < S))
    (hF : Cases k X Y w R S) :
    2*eG < 3*k+Y ∨ eI+eG < 2*(X+Y-3*k) := by
  unfold Cases at hF
  rcases hI with hi|hi|hi
  · omega
  · omega
  · have := hr' hi.1
    omega

/-- t is twice the scaled threshold m. -/
def Works (k y x e t : Int) : Prop :=
  0 < e ∧ e < 3*k ∧ 28*k+x+e ≤ t ∧ 56*k+4*e ≤ t ∧ t < 2*y

theorem choose (k X Y eG eI : Int) (hy : 0 < Y ∧ Y ≤ X)
    (hx : 2*X+Y ≤ 8*k ∧ 3*(X-2*Y) < 5*k)
    (hg : 0 < eG) (hi : 0 < eI)
    (hs : 2*eG < 3*k+Y ∨ eI+eG < 2*(X+Y-3*k)) :
    (∃ t, Works k (31*k+Y) (31*k+Y) eG t) ∨
    (∃ t, Works k (31*k+Y) (31*k+X) eI t) := by
  unfold Works
  by_cases g : 2*eG < 3*k+Y
  · refine Or.inl ⟨max (59*k+Y+eG) (56*k+4*eG),?_⟩
    omega
  · refine Or.inr ⟨max (59*k+X+eI) (56*k+4*eI),?_⟩
    omega

set_option maxHeartbeats 1800000 in
/-- The ceiling and both floors in the final query, and all seven cut bounds.
Here x,b,d,K,qB,qE,qW,M,U,V,Z are actual point counts, y and e are
scaled by 87, and t is the doubled scaled threshold. U,V,Z are the
numbers left in BE, EW, BW. The use of the small-intersection gap for
the reply is the last hypothesis of the implication. -/
theorem finish (k y x b d e t K qB qE qW M : Int)
    (hy : 31*k < y) (hy' : 3*y ≤ 101*k)
    (hx : y ≤ 87*x) (hx' : 87*x ≤ 35*k)
    (hb : x+b ≤ k) (hd : x+d ≤ k)
    (hs : 87*(x+b+d)+e = 115*k)
    (ht : Works k y (87*x) e t)
    (hu : K = 3*k-x-b-d) (hB : qB = k-x-b)
    (hE : qE = k-x-d) (hW : qW = k-b-d)
    (hM : M = (73*k+86)/87+1) :
    ∃ U V Z : Int,
      0 ≤ U ∧ U ≤ x ∧ 0 ≤ V ∧ V ≤ d ∧ 0 ≤ Z ∧ Z ≤ b ∧
      K-(qB+qE+U+V+Z) ≤ M ∧ 87*(V+Z) < y ∧
      ∀ i j l : Int, i ≤ U → 0 ≤ j → j ≤ V → 0 ≤ l → l ≤ Z → 87*(j+l) ≤ 28*k →
        qB+qE+i+j+l ≤ 3*M-K ∧
        2*i+qB+qE ≤ 2*M-k ∧ 2*j+qE ≤ 2*M-k ∧ 2*l+qB ≤ 2*M-k ∧
        qB+qE+qW+2*(j+l) ≤ 2*(2*M-k) ∧
        2*i+2*l+3*qB+qE ≤ 2*(2*M-k) ∧
        2*i+2*j+3*qE+qB ≤ 2*(2*M-k) := by
  unfold Works at ht
  let U := (348*x+56*k-2*t+347)/348
  let V := (t+174*qB-174*qE)/348
  let Z := (t-174*qB+174*qE)/348
  refine ⟨U,V,Z,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals omega

end Seven
