import BuildSpectrum

/-! Explicit integer certificates. Each intermediate cut is the nearest integer
to a cumulative affine weight. Each amount is the difference of adjacent cuts.
The arguments x, y, z are unscaled cardinalities throughout this file. -/
namespace Nine

private theorem spanCount (a b : Nat) (h : a ≤ b) : ∃ t, a+t = b :=
  ⟨b-a, by omega⟩

private theorem rnd276 (p q : Nat) (h : q ≤ p) :
    ∃ n : Nat, 276*n+q ≤ p+138 ∧ p < 276*n+q+138 :=
  ⟨(p-q+138)/276, by omega⟩

private theorem rnd920 (p q : Nat) (h : q ≤ p) :
    ∃ n : Nat, 920*n+q ≤ p+460 ∧ p < 920*n+q+460 :=
  ⟨(p-q+460)/920, by omega⟩

/- Mask order for P1, P2, P3, Q1, Q2, Q3 respectively.
    (50)  (28)  (10,37)  (2,16,32)  (4,16,8)  (9,3,34,6,12) -/
set_option maxHeartbeats 800000 in
theorem weightsI (k x y z a b c : Nat)
    (qa : a+y+z = k) (qb : b+x+z = k) (qc : c+x+y = k) (xy : x ≤ y) (yz : y ≤ z)
    (left : 46*y ≤ 13*k) (right : 46*z ≤ 24*k) :
    ∃ z1 z2 a1 a2 a3 b1 b2 b3 c1 c2 c3 c4 c5 : Nat,
      z1 + z2 = z ∧
      a1 + a2 + a3 = a ∧
      b1 + b2 + b3 = b ∧
      c1 + c2 + c3 + c4 + c5 = c ∧
      z2 + c1 + c2 ≤ budget k ∧
      x + z1 + a1 + c2 + c3 + c4 ≤ budget k ∧
      y + z2 + b1 + c4 + c5 ≤ budget k ∧
      y + z1 + b3 + c1 + c5 ≤ budget k ∧
      x + y + a2 + b2 ≤ budget k ∧
      x + z2 + a3 + c3 ≤ budget k := by
  obtain ⟨z1,hz1⟩ := rnd276 (115*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := spanCount z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd276 (60*k) (115*z) (by grind)
  obtain ⟨ua2,hua2⟩ := rnd276 (156*k) (276*y+115*z) (by grind)
  obtain ⟨a2,ha2⟩ := spanCount a1 ua2 (by grind)
  obtain ⟨a3,ha3⟩ := spanCount ua2 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd276 (114*k) (161*z) (by grind)
  obtain ⟨ub2,hub2⟩ := rnd276 (216*k) (276*x+161*z) (by grind)
  obtain ⟨b2,hb2⟩ := spanCount b1 ub2 (by grind)
  obtain ⟨b3,hb3⟩ := spanCount ub2 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd276 (60*k) (0) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd276 (114*k) (0) (by grind)
  obtain ⟨c2,hc2⟩ := spanCount c1 uc2 (by grind)
  obtain ⟨uc3,huc3⟩ := rnd276 (192*k) (276*x) (by grind)
  obtain ⟨c3,hc3⟩ := spanCount uc2 uc3 (by grind)
  obtain ⟨uc4,huc4⟩ := rnd276 (198*k) (276*x) (by grind)
  obtain ⟨c4,hc4⟩ := spanCount uc3 uc4 (by grind)
  obtain ⟨c5,hc5⟩ := spanCount uc4 c (by grind)
  have upper : 33*k+92 < 46*(budget k+1) := by unfold budget; omega
  refine ⟨z1,z2,a1,a2,a3,b1,b2,b3,c1,c2,c3,c4,c5,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

/- Mask order for P1, P2, P3, Q1, Q2, Q3 respectively.
    (7,35)  (44,52)  (25,26,50)  (1)  (4,32)  (3,16,40) -/
set_option maxHeartbeats 800000 in
theorem weightsIIa (k x y z a b c : Nat)
    (qa : a+y+z = k) (qb : b+x+z = k) (qc : c+x+y = k) (xy : x ≤ y) (yz : y ≤ z)
    (left : 13*k ≤ 46*y) (right : 46*z ≤ 23*k)
    (side : 92*y ≤ 46*z+13*k) :
    ∃ x1 x2 y1 y2 z1 z2 z3 b1 b2 c1 c2 c3 : Nat,
      x1 + x2 = x ∧
      y1 + y2 = y ∧
      z1 + z2 + z3 = z ∧
      b1 + b2 = b ∧
      c1 + c2 + c3 = c ∧
      x1 + x2 + z1 + a + c1 ≤ budget k ∧
      x1 + x2 + z2 + z3 + c1 ≤ budget k ∧
      x1 + y1 + y2 + b1 ≤ budget k ∧
      y1 + z1 + z2 + c3 ≤ budget k ∧
      y2 + z1 + z2 + z3 + c2 ≤ budget k ∧
      x2 + y1 + y2 + z3 + b2 + c3 ≤ budget k := by
  obtain ⟨x1,hx1⟩ := rnd920 (637*x) (0) (by grind)
  obtain ⟨x2,hx2⟩ := spanCount x1 x (by grind)
  obtain ⟨y1,hy1⟩ := rnd920 (52*k+736*y) (0) (by grind)
  obtain ⟨y2,hy2⟩ := spanCount y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd920 (460*y+598*z) (299*k) (by grind)
  obtain ⟨uz2,huz2⟩ := rnd920 (460*y+280*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := spanCount z1 uz2 (by grind)
  obtain ⟨z3,hz3⟩ := spanCount uz2 z (by grind)
  obtain ⟨b1,hb1⟩ := rnd920 (634*k) (637*x+736*y+92*z) (by grind)
  obtain ⟨b2,hb2⟩ := spanCount b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd920 (39*k+460*y+322*z) (920*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd920 (546*k+276*y) (920*x+188*z) (by grind)
  obtain ⟨c2,hc2⟩ := spanCount c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := spanCount uc2 c (by grind)
  have upper : 33*k+92 < 46*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,z3,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

/- Mask order for P1, P2, P3, Q1, Q2, Q3 respectively.
    (7,35)  (44,52)  (25,26,50)  (1)  (4,32)  (3,16,40) -/
set_option maxHeartbeats 800000 in
theorem weightsIIb (k x y z a b c : Nat)
    (qa : a+y+z = k) (qb : b+x+z = k) (qc : c+x+y = k) (xy : x ≤ y) (yz : y ≤ z)
    (left : 13*k ≤ 46*y) (right : 46*z ≤ 23*k) (line : 138*y+92*z ≤ 100*k)
    (side : 46*z+13*k ≤ 92*y) :
    ∃ x1 x2 y1 y2 z1 z2 z3 b1 b2 c1 c2 c3 : Nat,
      x1 + x2 = x ∧
      y1 + y2 = y ∧
      z1 + z2 + z3 = z ∧
      b1 + b2 = b ∧
      c1 + c2 + c3 = c ∧
      x1 + x2 + z1 + a + c1 ≤ budget k ∧
      x1 + x2 + z2 + z3 + c1 ≤ budget k ∧
      x1 + y1 + y2 + b1 ≤ budget k ∧
      y1 + z1 + z2 + c3 ≤ budget k ∧
      y2 + z1 + z2 + z3 + c2 ≤ budget k ∧
      x2 + y1 + y2 + z3 + b2 + c3 ≤ budget k := by
  obtain ⟨x1,hx1⟩ := rnd920 (512*x) (0) (by grind)
  obtain ⟨x2,hx2⟩ := spanCount x1 x (by grind)
  obtain ⟨y1,hy1⟩ := rnd920 (10*k+966*z) (391*y) (by grind)
  obtain ⟨y2,hy2⟩ := spanCount y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd920 (184*y+736*z) (260*k) (by grind)
  obtain ⟨uz2,huz2⟩ := rnd920 (1288*y) (368*z) (by grind)
  obtain ⟨z2,hz2⟩ := spanCount z1 uz2 (by grind)
  obtain ⟨z3,hz3⟩ := spanCount uz2 z (by grind)
  obtain ⟨b1,hb1⟩ := rnd920 (510*k+138*z) (512*x+713*y) (by grind)
  obtain ⟨b2,hb2⟩ := spanCount b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd920 (736*y+184*z) (920*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd920 (670*k+230*z) (920*x+575*y) (by grind)
  obtain ⟨c2,hc2⟩ := spanCount c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := spanCount uc2 c (by grind)
  have upper : 33*k+92 < 46*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,z3,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

end Nine
