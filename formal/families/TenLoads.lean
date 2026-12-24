import Triples

/-! Piecewise affine cuts for 7 bins. All x, y, z are unscaled counts. -/
namespace Ten

def budget (k : Nat) := 101*k/150 + 2

private theorem difference (a b : Nat) (h : a ≤ b) : ∃ t, a+t = b :=
  ⟨b-a, by omega⟩

/- Masks for P1, P2, P3, Q1, Q2, Q3 respectively.
   (11)  (38)  (49,76)  (1,2,8)  (2,4)  (9,80,36) -/
def AmountsI (k x y z a b c : Nat) : Prop :=
  ∃ z1 z2 a1 a2 a3 b1 b2 c1 c2 c3 : Nat,
    z1 + z2 = z ∧
    a1 + a2 + a3 = a ∧
    b1 + b2 = b ∧
    c1 + c2 + c3 = c ∧
    x + z1 + a1 + c1 ≤ budget k ∧
    x + y + a2 + b1 ≤ budget k ∧
    y + z2 + b2 + c3 ≤ budget k ∧
    x + z2 + a3 + c1 ≤ budget k ∧
    z1 + c2 ≤ budget k ∧
    y + z1 + c3 ≤ budget k ∧
    z2 + c2 ≤ budget k

set_option maxHeartbeats 1400000 in
private theorem sizesILL (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 150*y ≤ 50*k)
    (_s0 : 150*x+150*y+7500*z ≤ 5050*k)
    (_s1 : 150*x+7500*z ≤ 15000*y)
    : AmountsI k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 7350*n+q ≤ p+3675 ∧ p < 7350*n+q+3675 :=
    ⟨(p-q+3675)/7350, by omega⟩
  obtain ⟨z1,hz1⟩ := rnd (6756*y+300*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (2254*k) (9*x+5862*y+450*z) (by grind)
  obtain ⟨ua2,hua2⟩ := rnd (4654*k) (9*x+13062*y+450*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 ua2 (by grind)
  obtain ⟨a3,ha3⟩ := difference ua2 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (2549*k) (7350*x+150*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (2253*k+150*y+150*z) (7059*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (7202*k) (7350*x+6906*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨z1,z2,a1,a2,a3,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesILR (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 150*y ≤ 50*k)
    (_s0 : 150*x+150*y+7500*z ≤ 5050*k)
    (_s1 : ¬ (150*x+7500*z ≤ 15000*y))
    : AmountsI k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 30300*n+q ≤ p+15150 ∧ p < 30300*n+q+15150 :=
    ⟨(p-q+15150)/30300, by omega⟩
  obtain ⟨z1,hz1⟩ := rnd (15150*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (10504*k) (1212*y+15150*z) (by grind)
  obtain ⟨ua2,hua2⟩ := rnd (19796*k) (29088*y+15150*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 ua2 (by grind)
  obtain ⟨a3,ha3⟩ := difference ua2 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (11110*k+231*y) (29391*x+1800*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (9898*k) (28857*x+231*y) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (29088*k) (30300*x+231*y+13350*z) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨z1,z2,a1,a2,a3,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIR (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 150*y ≤ 50*k)
    (_s0 : ¬ (150*x+150*y+7500*z ≤ 5050*k))
    : AmountsI k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 14700*n+q ≤ p+7350 ∧ p < 14700*n+q+7350 :=
    ⟨(p-q+7350)/14700, by omega⟩
  obtain ⟨z1,hz1⟩ := rnd (7350*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (450*k) (450*y+450*z) (by grind)
  obtain ⟨ua2,hua2⟩ := rnd (14250*k) (14250*y+14250*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 ua2 (by grind)
  obtain ⟨a3,ha3⟩ := difference ua2 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (10054*k) (14700*x+7800*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (4802*k) (14250*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (9751*k) (14553*x) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨z1,z2,a1,a2,a3,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

theorem amountsI (k x y z a b c : Nat)
    (qa : a+y+z = k) (qb : b+x+z = k) (qc : c+x+y = k) (xy : x ≤ y) (yz : y ≤ z)
    (reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 150*y ≤ 50*k) :
    AmountsI k x y z a b c := by
  by_cases s0 : 150*x+150*y+7500*z ≤ 5050*k
  · by_cases s1 : 150*x+7500*z ≤ 15000*y
    · exact sizesILL k x y z a b c qa qb qc xy yz reg s0 s1
    exact sizesILR k x y z a b c qa qb qc xy yz reg s0 s1
  exact sizesIR k x y z a b c qa qb qc xy yz reg s0

/- Masks for P1, P2, P3, Q1, Q2, Q3 respectively.
   (81,104)  (13,35)  (26,100)  (48,64)  (1,6,36)  (12,20,72,80) -/
def AmountsII (k x y z a b c : Nat) : Prop :=
  ∃ x1 x2 y1 y2 z1 z2 a1 a2 b1 b2 b3 c1 c2 c3 c4 : Nat,
    x1 + x2 = x ∧
    y1 + y2 = y ∧
    z1 + z2 = z ∧
    a1 + a2 = a ∧
    b1 + b2 + b3 = b ∧
    c1 + c2 + c3 + c4 = c ∧
    x1 + y1 + y2 + b1 ≤ budget k ∧
    y2 + z1 + b2 ≤ budget k ∧
    y1 + z2 + b2 + b3 + c1 + c2 ≤ budget k ∧
    x2 + y1 + z1 + c1 + c3 ≤ budget k ∧
    x1 + z1 + a1 + c2 + c4 ≤ budget k ∧
    x2 + y2 + z2 + a1 + b3 ≤ budget k ∧
    x1 + x2 + z2 + a2 + c3 + c4 ≤ budget k

set_option maxHeartbeats 1400000 in
private theorem sizesIILL (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 50*k ≤ 150*y ∧ 150*y ≤ 150*x+58*k ∧ 2*(150*x)+9*(150*y) ≤ 771*k)
    (_s0 : 7500*x+450*y+150*z ≤ 2700*k)
    (_s1 : 850*k+3750*x ≤ 2550*y)
    : AmountsII k x y z a b c := by
  have down (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 2400*n+q ≤ p ∧ p < 2400*n+q+2400 :=
    ⟨(p-q)/2400, by omega⟩
  have up (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 2400*n+q ≤ p+2399 ∧ p ≤ 2400*n+q :=
    ⟨(p-q+2399)/2400, by omega⟩
  obtain ⟨x1,hx1⟩ := up (0) (0) (by grind)
  obtain ⟨x2,hx2⟩ := difference x1 x (by grind)
  obtain ⟨y1,hy1⟩ := down (600*x+3000*y) (992*k) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := down (825*k) (525*x+75*y) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := down (0) (0) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := up (1326*k) (750*x+1650*y) (by grind)
  obtain ⟨ub2,hub2⟩ := up (951*k) (75*x+525*y) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 ub2 (by grind)
  obtain ⟨b3,hb3⟩ := difference ub2 b (by grind)
  obtain ⟨c1,hc1⟩ := up (1609*k) (3218*y) (by grind)
  obtain ⟨uc2,huc2⟩ := up (2359*k+525*x) (4725*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨uc3,huc3⟩ := up (2359*k) (2400*x+3982*y) (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 uc3 (by grind)
  obtain ⟨c4,hc4⟩ := difference uc3 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,a1,a2,b1,b2,b3,c1,c2,c3,c4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIILRL (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 50*k ≤ 150*y ∧ 150*y ≤ 150*x+58*k ∧ 2*(150*x)+9*(150*y) ≤ 771*k)
    (_s0 : 7500*x+450*y+150*z ≤ 2700*k)
    (_s1 : ¬ (850*k+3750*x ≤ 2550*y))
    (_s2 : 2400*k+3750*x ≤ 7200*y)
    : AmountsII k x y z a b c := by
  have down (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 37200*n+q ≤ p ∧ p < 37200*n+q+37200 :=
    ⟨(p-q)/37200, by omega⟩
  have up (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 37200*n+q ≤ p+37199 ∧ p ≤ 37200*n+q :=
    ⟨(p-q+37199)/37200, by omega⟩
  obtain ⟨x1,hx1⟩ := up (7072*k+31200*x) (21216*y) (by grind)
  obtain ⟨x2,hx2⟩ := difference x1 x (by grind)
  obtain ⟨y1,hy1⟩ := down (50220*y) (15996*k+372*z) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := down (10790*k+3162*z) (3000*x+1494*y) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := down (5952*k) (5952*y+5952*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := up (17976*k) (31200*x+15240*y+744*z) (by grind)
  obtain ⟨ub2,hub2⟩ := up (16238*k+1506*y) (28200*x+6510*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 ub2 (by grind)
  obtain ⟨b3,hb3⟩ := difference ub2 b (by grind)
  obtain ⟨c1,hc1⟩ := up (33477*k) (66954*y) (by grind)
  obtain ⟨uc2,huc2⟩ := up (32610*k+3000*x+2790*z) (66954*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨uc3,huc3⟩ := up (36459*k) (69942*y) (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 uc3 (by grind)
  obtain ⟨c4,hc4⟩ := difference uc3 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,a1,a2,b1,b2,b3,c1,c2,c3,c4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIILRR (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 50*k ≤ 150*y ∧ 150*y ≤ 150*x+58*k ∧ 2*(150*x)+9*(150*y) ≤ 771*k)
    (_s0 : 7500*x+450*y+150*z ≤ 2700*k)
    (_s1 : ¬ (850*k+3750*x ≤ 2550*y))
    (_s2 : ¬ (2400*k+3750*x ≤ 7200*y))
    : AmountsII k x y z a b c := by
  have down (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 147000*n+q ≤ p ∧ p < 147000*n+q+147000 :=
    ⟨(p-q)/147000, by omega⟩
  have up (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 147000*n+q ≤ p+146999 ∧ p ≤ 147000*n+q :=
    ⟨(p-q+146999)/147000, by omega⟩
  obtain ⟨x1,hx1⟩ := up (37360*k+138000*x) (112080*y) (by grind)
  obtain ⟨x2,hx2⟩ := difference x1 x (by grind)
  obtain ⟨y1,hy1⟩ := down (3600*x+195066*y) (60906*k+4998*z) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := down (49073*k+14259*z) (1800*x+26973*y) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := down (23520*k) (23520*y+23520*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := up (60468*k) (139800*x+21468*y+9996*z) (by grind)
  obtain ⟨ub2,hub2⟩ := up (46013*k+67467*y) (139800*x+32781*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 ub2 (by grind)
  obtain ⟨b3,hb3⟩ := difference ub2 b (by grind)
  obtain ⟨c1,hc1⟩ := up (131472*k+1800*x) (264096*y) (by grind)
  obtain ⟨uc2,huc2⟩ := up (122427*k+1800*x+9261*z) (243507*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨uc3,huc3⟩ := up (139128*k) (10800*x+259584*y) (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 uc3 (by grind)
  obtain ⟨c4,hc4⟩ := difference uc3 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,a1,a2,b1,b2,b3,c1,c2,c3,c4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIIRL (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 50*k ≤ 150*y ∧ 150*y ≤ 150*x+58*k ∧ 2*(150*x)+9*(150*y) ≤ 771*k)
    (_s0 : ¬ (7500*x+450*y+150*z ≤ 2700*k))
    (_s1 : 922500*x+18450*z ≤ 310000*k+10950*y)
    : AmountsII k x y z a b c := by
  have down (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 7392450*n+q ≤ p ∧ p < 7392450*n+q+7392450 :=
    ⟨(p-q)/7392450, by omega⟩
  have up (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 7392450*n+q ≤ p+7392449 ∧ p ≤ 7392450*n+q :=
    ⟨(p-q+7392449)/7392450, by omega⟩
  obtain ⟨x1,hx1⟩ := up (4125628*k+331500*x) (5900700*y) (by grind)
  obtain ⟨x2,hx2⟩ := difference x1 x (by grind)
  obtain ⟨y1,hy1⟩ := down (10044450*y) (3173781*k+232050*x) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := down (4439006*k) (3779100*x+2221050*y) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := down (0) (0) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := up (170391*k) (66300*x+298350*y) (by grind)
  obtain ⟨ub2,hub2⟩ := up (3679650*x+5469750*y) (2975986*k) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 ub2 (by grind)
  obtain ⟨b3,hb3⟩ := difference ub2 b (by grind)
  obtain ⟨c1,hc1⟩ := up (7753947*k) (3017100*x+13576950*y) (by grind)
  obtain ⟨uc2,huc2⟩ := up (5368311*k+3779100*x) (12563850*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨uc3,huc3⟩ := up (5452350*k+3746400*x) (12711000*y) (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 uc3 (by grind)
  obtain ⟨c4,hc4⟩ := difference uc3 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,a1,a2,b1,b2,b3,c1,c2,c3,c4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIIRR (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 50*k ≤ 150*y ∧ 150*y ≤ 150*x+58*k ∧ 2*(150*x)+9*(150*y) ≤ 771*k)
    (_s0 : ¬ (7500*x+450*y+150*z ≤ 2700*k))
    (_s1 : ¬ (922500*x+18450*z ≤ 310000*k+10950*y))
    : AmountsII k x y z a b c := by
  have down (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 725474400*n+q ≤ p ∧ p < 725474400*n+q+725474400 :=
    ⟨(p-q)/725474400, by omega⟩
  have up (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 725474400*n+q ≤ p+725474399 ∧ p ≤ 725474400*n+q :=
    ⟨(p-q+725474399)/725474400, by omega⟩
  obtain ⟨x1,hx1⟩ := up (368205600*x+303029916*z) (292093116*y) (by grind)
  obtain ⟨x2,hx2⟩ := difference x1 x (by grind)
  obtain ⟨y1,hy1⟩ := down (855380436*y) (175172138*k+37187100*x+134073036*z) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := down (82398537*k+118053750*x+196568802*z) (30668502*y) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := down (261872856*k) (267489432*y+259064568*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := up (350848940*k) (264459000*x+275458128*y+253459872*z) (by grind)
  obtain ⟨ub2,hub2⟩ := up (591634761*k) (449072250*x+74633850*y+624590250*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 ub2 (by grind)
  obtain ⟨b3,hb3⟩ := difference ub2 b (by grind)
  obtain ⟨c1,hc1⟩ := up (581259697*k+240534150*z) (438135450*x+1116805050*y) (by grind)
  obtain ⟨uc2,huc2⟩ := up (618191311*k+62495766*z) (118053750*x+1152790866*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨uc3,huc3⟩ := up (618191311*k+62495766*z) (118053750*x+1152790866*y) (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 uc3 (by grind)
  obtain ⟨c4,hc4⟩ := difference uc3 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,a1,a2,b1,b2,b3,c1,c2,c3,c4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

theorem amountsII (k x y z a b c : Nat)
    (qa : a+y+z = k) (qb : b+x+z = k) (qc : c+x+y = k) (xy : x ≤ y) (yz : y ≤ z)
    (reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 50*k ≤ 150*y ∧ 150*y ≤ 150*x+58*k ∧ 2*(150*x)+9*(150*y) ≤ 771*k) :
    AmountsII k x y z a b c := by
  by_cases s0 : 7500*x+450*y+150*z ≤ 2700*k
  · by_cases s1 : 850*k+3750*x ≤ 2550*y
    · exact sizesIILL k x y z a b c qa qb qc xy yz reg s0 s1
    by_cases s2 : 2400*k+3750*x ≤ 7200*y
    · exact sizesIILRL k x y z a b c qa qb qc xy yz reg s0 s1 s2
    exact sizesIILRR k x y z a b c qa qb qc xy yz reg s0 s1 s2
  by_cases s1 : 922500*x+18450*z ≤ 310000*k+10950*y
  · exact sizesIIRL k x y z a b c qa qb qc xy yz reg s0 s1
  exact sizesIIRR k x y z a b c qa qb qc xy yz reg s0 s1

/- Masks for P1, P2, P3, Q1, Q2, Q3 respectively.
   (7)  (58,106)  (28,81)  (1,4)  (2,32,8)  (5,16,72) -/
def AmountsIII (k x y z a b c : Nat) : Prop :=
  ∃ y1 y2 z1 z2 a1 a2 b1 b2 b3 c1 c2 c3 : Nat,
    y1 + y2 = y ∧
    z1 + z2 = z ∧
    a1 + a2 = a ∧
    b1 + b2 + b3 = b ∧
    c1 + c2 + c3 = c ∧
    x + z2 + a1 + c1 ≤ budget k ∧
    x + y1 + y2 + b1 ≤ budget k ∧
    x + z1 + a2 + c1 ≤ budget k ∧
    y1 + y2 + z1 + b3 + c3 ≤ budget k ∧
    y1 + z1 + z2 + c2 ≤ budget k ∧
    y1 + y2 + b2 ≤ budget k ∧
    y2 + z2 + c3 ≤ budget k

set_option maxHeartbeats 1400000 in
private theorem sizesIII (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 58*k ≤ 150*y ∧ 150*y ≤ 65*k ∧ 150*x+58*k ≤ 150*y ∧ 150*y+2*(150*z) ≤ 199*k)
    : AmountsIII k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 2100*n+q ≤ p+1050 ∧ p < 2100*n+q+1050 :=
    ⟨(p-q+1050)/2100, by omega⟩
  obtain ⟨y1,hy1⟩ := rnd (1800*y) (696*k) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd (127*k+2100*z) (1650*y) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (1003*k) (2250*y) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (1154*k) (2100*x+1500*y) (by grind)
  obtain ⟨ub2,hub2⟩ := rnd (1658*k) (2100*x+1500*y) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 ub2 (by grind)
  obtain ⟨b3,hb3⟩ := difference ub2 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (538*k+600*y) (2100*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (1255*k) (2100*x+150*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 101*k+300 < 150*(budget k+1) := by unfold budget; omega
  refine ⟨y1,y2,z1,z2,a1,a2,b1,b2,b3,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

theorem amountsIII (k x y z a b c : Nat)
    (qa : a+y+z = k) (qb : b+x+z = k) (qc : c+x+y = k) (xy : x ≤ y) (yz : y ≤ z)
    (reg : 150*z ≤ 101*k ∧ 150*x+150*y+150*z ≤ 199*k ∧ 58*k ≤ 150*y ∧ 150*y ≤ 65*k ∧ 150*x+58*k ≤ 150*y ∧ 150*y+2*(150*z) ≤ 199*k) :
    AmountsIII k x y z a b c := by
  exact sizesIII k x y z a b c qa qb qc xy yz reg

end Ten
