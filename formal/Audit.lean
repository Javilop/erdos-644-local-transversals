import Spectrum
import Seven
open LocalPairs Seven

#print axioms LocalPairs.query
example : ∀ {N C p u v : Nat} {s : Nat → Prop} {bad : Nat → Nat → Nat → Prop} (_h : Spectrum N C bad s) (_hp : s p) (_hu : 2*p + u ≤ 2*N) (_hv : 2*p + v ≤ 2*N) (_hs : 2*p + u + v + 2*C = 4*N), ∃ x y z, s x ∧ s y ∧ s z ∧ x ≤ y ∧ y ≤ z ∧ y+z ≤ N ∧ x+y+z+C ≤ 2*N ∧ (x=p ∨ y=p ∨ z=p) ∧ 2*x ≤ u ∧ 2*y ≤ max u v ∧ 2*z ≤ max (2*p) (max u v) ∧ 2*(x+y) ≤ 2*p+u ∧ 2*(y+z) ≤ max (2*p+max u v) (u+v) ∧ (y=p → 2*z ≤ max u v) ∧ ¬ bad x y z := @LocalPairs.query
#print axioms LocalPairs.gap8
example : ∀ {k : Nat} {s : Nat → Prop} (_h : Spectrum (43*k) (34*k) (bad8 k) s), ∀ p, s p → p < 8*k ∨ 22*k < p := @LocalPairs.gap8
#print axioms LocalPairs.gap9
example : ∀ {k : Nat} {s : Nat → Prop} (_h : Spectrum (46*k) (33*k) (bad9 k) s), ∀ p, s p → p < 11*k ∨ 24*k < p := @LocalPairs.gap9
#print axioms LocalPairs.gap10
example : ∀ {k : Nat} {s : Nat → Prop} (_h : Spectrum (150*k) (101*k) (bad10 k) s), ∀ p, s p → p < 11*k ∨ (65*k < p ∧ p < 69*k) ∨ 101*k < p := @LocalPairs.gap10
#print axioms LocalPairs.round8
example : ∀ (k p u v : Nat) (_hp : p ≤ k) (_hu : 86*p + u ≤ 86*k) (_hv : 86*p + v ≤ 86*k) (_hs : 86*p + u + v + 68*k = 172*k), ∃ a b : Nat, a ≤ k-p ∧ b ≤ k-p ∧ p+a+b ≤ 34*k/43+2 ∧ 86*(k-p-a) ≤ u ∧ 86*(k-p-b) ≤ v := @LocalPairs.round8
#print axioms LocalPairs.round9
example : ∀ (k p u v : Nat) (_hp : p ≤ k) (_hu : 92*p + u ≤ 92*k) (_hv : 92*p + v ≤ 92*k) (_hs : 92*p + u + v + 66*k = 184*k), ∃ a b : Nat, a ≤ k-p ∧ b ≤ k-p ∧ p+a+b ≤ 33*k/46+2 ∧ 92*(k-p-a) ≤ u ∧ 92*(k-p-b) ≤ v := @LocalPairs.round9
#print axioms LocalPairs.round10
example : ∀ (k p u v : Nat) (_hp : p ≤ k) (_hu : 300*p + u ≤ 300*k) (_hv : 300*p + v ≤ 300*k) (_hs : 300*p + u + v + 202*k = 600*k), ∃ a b : Nat, a ≤ k-p ∧ b ≤ k-p ∧ p+a+b ≤ 101*k/150+2 ∧ 300*(k-p-a) ≤ u ∧ 300*(k-p-b) ≤ v := @LocalPairs.round10
#print axioms LocalPairs.transfer8
example : ∀ (k b a : Nat) (_hb' : b ≤ 26*k) (_ha : a ≤ 16*k) (_h : 34*k ≤ b+a), let q := b+a-34*k; q ≤ 34*k-b ∧ (44*k-b)+8*k+(16*k-a)+q ≤ 34*k ∧ 43*k-b ≤ 44*k-b ∧ 43*k ≤ 44*k-b+26*k ∧ 138*k-4*b-(2*a-16*k) ≤ 44*k-b+26*k := @LocalPairs.transfer8
#print axioms LocalPairs.standard8
example : ∀ (k b a : Nat) (_hb : 22*k ≤ b) (_hb' : b ≤ 26*k) (_h : b+a ≤ 34*k), 43*k-b ≤ 26*k ∧ 138*k-4*b-(2*a-16*k) ≤ 52*k+(34*k-b-a) := @LocalPairs.standard8
#print axioms LocalPairs.capacities9
example : ∀ (k s u v : Nat) (_hu : u ≤ 11*k) (_hv : v+4*24*k ≤ 4*46*k) (_hs : 2*(s-22*k) ≤ s), u+22*k ≤ 33*k ∧ s ≤ 2*(22*k) ∧ 46*k ≤ 3*(22*k) ∧ v ≤ 4*(22*k) := @LocalPairs.capacities9
#print axioms LocalPairs.diagonals10
example : ∀ (k p w x y : Nat) (_hp : p ≤ 11*k) (_hw : w ≤ 11*k) (_hx : x ≤ 69*k) (_hy : y ≤ 69*k), 12*x+3*y+12*w+4*p ≤ 12*(101*k) ∧ 6*x+9*y+12*w+4*p ≤ 12*(101*k) := @LocalPairs.diagonals10
#print axioms LocalPairs.total10
example : ∀ (k s t w : Nat) (_hs : s ≤ 276*k) (_hst : s ≤ 160*k+t) (_hw : w ≤ 11*k), 4*(300*k+s+3*w) ≤ 4*(6*101*k)+t := @LocalPairs.total10
#print axioms Seven.exclusion
example : ∀ {k y : Int} {s : Int → Prop} (_h : Closure k y s), ∀ p, s p → p < y → p ≤ 28*k := @Seven.exclusion
#print axioms Seven.offsets
example : ∀ (k X Y w R : Int) (_hw : 0 < w ∧ w < Y) (_hR : 0 ≤ R) (_hr : 2*X+Y ≤ 8*k) (_hab : 3*k+w < 3*Y ∨ X+3*k+4*w+R < 7*Y ∨ 3*X < 5*k+3*Y-3*w), 15*X < 53*k ∧ 3*(X-2*Y) < 5*k ∧ (3*k < X → k ≤ Y ∨ R < 7*Y-X-3*k-4*w) := @Seven.offsets
#print axioms Seven.no4
example : ∀ (k X Y w R S : Int) (_hy : 0 < w ∧ w < Y ∧ Y ≤ X) (_hx : 2*X+Y ≤ 8*k ∧ 15*X < 53*k) (_hr : R < -X+6*Y-3*w) (_hI : 31*k-4*X < 2*S ∨ 0 < -3*k+4*Y-2*X-2*w+S-R ∨ 3*k < X) (_hF : Cases k X Y w R S), 2*R ≤ 31*k-2*X-2*Y := @Seven.no4
#print axioms Seven.compare
example : ∀ (k X Y w C R S eG eI : Int) (_hy : 0 < w ∧ w < Y ∧ Y ≤ X) (_hx : 2*X+Y ≤ 8*k ∧ 15*X < 53*k ∧ 3*(X-2*Y) < 5*k) (_hc : C ≤ R ∧ C ≤ 8*k-2*X-Y) (_hr : R < -X+6*Y-3*w) (_hr' : 3*k < X → k ≤ Y ∨ R < 7*Y-X-3*k-4*w) (_hG : eG < -3*k+4*X-2*Y-2*w+max C (R-3*k)-S) (_hI : eI < -3*k+4*Y-2*X-2*w+S-R ∨ 31*k-4*X < 2*S ∨ (3*k < X ∧ -5*k+3*X+2*Y-w < S)) (_hF : Cases k X Y w R S), 2*eG < 3*k+Y ∨ eI+eG < 2*(X+Y-3*k) := @Seven.compare
#print axioms Seven.choose
example : ∀ (k X Y eG eI : Int) (_hy : 0 < Y ∧ Y ≤ X) (_hx : 2*X+Y ≤ 8*k ∧ 3*(X-2*Y) < 5*k) (_hg : 0 < eG) (_hi : 0 < eI) (_hs : 2*eG < 3*k+Y ∨ eI+eG < 2*(X+Y-3*k)), (∃ t, Works k (31*k+Y) (31*k+Y) eG t) ∨ (∃ t, Works k (31*k+Y) (31*k+X) eI t) := @Seven.choose
#print axioms Seven.finish
example : ∀ (k y x b d e t K qB qE qW M : Int) (_hy : 31*k < y) (_hy' : 3*y ≤ 101*k) (_hx : y ≤ 87*x) (_hx' : 87*x ≤ 35*k) (_hb : x+b ≤ k) (_hd : x+d ≤ k) (_hs : 87*(x+b+d)+e = 115*k) (_ht : Works k y (87*x) e t) (_hu : K = 3*k-x-b-d) (_hB : qB = k-x-b) (_hE : qE = k-x-d) (_hW : qW = k-b-d) (_hM : M = (73*k+86)/87+1), ∃ U V Z : Int, 0 ≤ U ∧ U ≤ x ∧ 0 ≤ V ∧ V ≤ d ∧ 0 ≤ Z ∧ Z ≤ b ∧ K-(qB+qE+U+V+Z) ≤ M ∧ 87*(V+Z) < y ∧ ∀ i j l : Int, i ≤ U → 0 ≤ j → j ≤ V → 0 ≤ l → l ≤ Z → 87*(j+l) ≤ 28*k → qB+qE+i+j+l ≤ 3*M-K ∧ 2*i+qB+qE ≤ 2*M-k ∧ 2*j+qE ≤ 2*M-k ∧ 2*l+qB ≤ 2*M-k ∧ qB+qE+qW+2*(j+l) ≤ 2*(2*M-k) ∧ 2*i+2*l+3*qB+qE ≤ 2*(2*M-k) ∧ 2*i+2*j+3*qE+qB ≤ 2*(2*M-k) := @Seven.finish
