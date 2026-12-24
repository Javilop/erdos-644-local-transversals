import Triples

/-! Piecewise affine cuts for 5 bins. All x, y, z are unscaled counts. -/
namespace Eight

def budget (k : Nat) := 34*k/43 + 2

private theorem difference (a b : Nat) (h : a ≤ b) : ∃ t, a+t = b :=
  ⟨b-a, by omega⟩

/- Masks for P1, P2, P3, Q1, Q2, Q3 respectively.
   (17)  (22,28)  (11,13)  (1,16)  (4,16)  (1,8,6) -/
def AmountsI (k x y z a b c : Nat) : Prop :=
  ∃ y1 y2 z1 z2 a1 a2 b1 b2 c1 c2 c3 : Nat,
    y1 + y2 = y ∧
    z1 + z2 = z ∧
    a1 + a2 = a ∧
    b1 + b2 = b ∧
    c1 + c2 + c3 = c ∧
    x + z1 + z2 + a1 + c1 ≤ budget k ∧
    y1 + z1 + c3 ≤ budget k ∧
    y1 + y2 + z2 + b1 + c3 ≤ budget k ∧
    y2 + z1 + z2 + c2 ≤ budget k ∧
    x + y1 + y2 + a2 + b2 ≤ budget k

set_option maxHeartbeats 1400000 in
private theorem sizesIL (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 43*x ≤ 12*k ∧ 43*x+43*z ≤ 34*k ∧ 43*y+43*z ≤ 41*k ∧ 43*z ≤ 22*k ∧ 43*x+43*y+43*z ≤ 52*k)
    (_s0 : 3311*x+5676*y ≤ 4902*z)
    : AmountsI k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 946*n+q ≤ p+473 ∧ p < 946*n+q+473 :=
    ⟨(p-q+473)/946, by omega⟩
  obtain ⟨y1,hy1⟩ := rnd (946*y) (0) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd (645*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (484*k) (946*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (660*k) (946*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (264*k) (946*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (858*k) (946*x+645*z) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 34*k+86 < 43*(budget k+1) := by unfold budget; omega
  refine ⟨y1,y2,z1,z2,a1,a2,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIRLL (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 43*x ≤ 12*k ∧ 43*x+43*z ≤ 34*k ∧ 43*y+43*z ≤ 41*k ∧ 43*z ≤ 22*k ∧ 43*x+43*y+43*z ≤ 52*k)
    (_s0 : ¬ (3311*x+5676*y ≤ 4902*z))
    (_s1 : 43*x+516*y+516*z ≤ 492*k)
    (_s2 : 215*x+817*z ≤ 946*y)
    : AmountsI k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 3526*n+q ≤ p+1763 ∧ p < 3526*n+q+1763 :=
    ⟨(p-q+1763)/3526, by omega⟩
  obtain ⟨y1,hy1⟩ := rnd (3268*z) (258*y) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd (3182*y) (344*z) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (1804*k) (3526*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (2460*k) (3526*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (984*k) (3526*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (3526*k) (3526*x+3526*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 34*k+86 < 43*(budget k+1) := by unfold budget; omega
  refine ⟨y1,y2,z1,z2,a1,a2,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIRLRL (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 43*x ≤ 12*k ∧ 43*x+43*z ≤ 34*k ∧ 43*y+43*z ≤ 41*k ∧ 43*z ≤ 22*k ∧ 43*x+43*y+43*z ≤ 52*k)
    (_s0 : ¬ (3311*x+5676*y ≤ 4902*z))
    (_s1 : 43*x+516*y+516*z ≤ 492*k)
    (_s2 : ¬ (215*x+817*z ≤ 946*y))
    (_s3 : 301*x+516*y+2064*z ≤ 1284*k)
    : AmountsI k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 27606*n+q ≤ p+13803 ∧ p < 27606*n+q+13803 :=
    ⟨(p-q+13803)/27606, by omega⟩
  obtain ⟨y1,hy1⟩ := rnd (21930*y+4902*z) (3311*x) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd (3913*x+6708*y+13029*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (14124*k) (27606*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (19260*k) (27606*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (7704*k) (27606*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (25038*k) (31519*x+6708*y+13029*z) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 34*k+86 < 43*(budget k+1) := by unfold budget; omega
  refine ⟨y1,y2,z1,z2,a1,a2,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIRLRR (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 43*x ≤ 12*k ∧ 43*x+43*z ≤ 34*k ∧ 43*y+43*z ≤ 41*k ∧ 43*z ≤ 22*k ∧ 43*x+43*y+43*z ≤ 52*k)
    (_s0 : ¬ (3311*x+5676*y ≤ 4902*z))
    (_s1 : 43*x+516*y+516*z ≤ 492*k)
    (_s2 : ¬ (215*x+817*z ≤ 946*y))
    (_s3 : ¬ (301*x+516*y+2064*z ≤ 1284*k))
    : AmountsI k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 86*n+q ≤ p+43 ∧ p < 86*n+q+43 :=
    ⟨(p-q+43)/86, by omega⟩
  obtain ⟨y1,hy1⟩ := rnd (86*y+86*z) (44*k) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd (52*k) (43*z) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (44*k) (86*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (60*k) (86*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (24*k) (86*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (26*k+43*z) (86*x) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 34*k+86 < 43*(budget k+1) := by unfold budget; omega
  refine ⟨y1,y2,z1,z2,a1,a2,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIRR (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 43*x ≤ 12*k ∧ 43*x+43*z ≤ 34*k ∧ 43*y+43*z ≤ 41*k ∧ 43*z ≤ 22*k ∧ 43*x+43*y+43*z ≤ 52*k)
    (_s0 : ¬ (3311*x+5676*y ≤ 4902*z))
    (_s1 : ¬ (43*x+516*y+516*z ≤ 492*k))
    : AmountsI k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 86*n+q ≤ p+43 ∧ p < 86*n+q+43 :=
    ⟨(p-q+43)/86, by omega⟩
  obtain ⟨y1,hy1⟩ := rnd (86*y+172*z) (88*k) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd (74*k) (86*z) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨a1,ha1⟩ := rnd (44*k) (86*z) (by grind)
  obtain ⟨a2,ha2⟩ := difference a1 a (by grind)
  obtain ⟨b1,hb1⟩ := rnd (60*k) (86*z) (by grind)
  obtain ⟨b2,hb2⟩ := difference b1 b (by grind)
  obtain ⟨c1,hc1⟩ := rnd (24*k) (86*x) (by grind)
  obtain ⟨uc2,huc2⟩ := rnd (4*k+86*z) (86*x) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 uc2 (by grind)
  obtain ⟨c3,hc3⟩ := difference uc2 c (by grind)
  have upper : 34*k+86 < 43*(budget k+1) := by unfold budget; omega
  refine ⟨y1,y2,z1,z2,a1,a2,b1,b2,c1,c2,c3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

theorem amountsI (k x y z a b c : Nat)
    (qa : a+y+z = k) (qb : b+x+z = k) (qc : c+x+y = k) (xy : x ≤ y) (yz : y ≤ z)
    (reg : 43*x ≤ 12*k ∧ 43*x+43*z ≤ 34*k ∧ 43*y+43*z ≤ 41*k ∧ 43*z ≤ 22*k ∧ 43*x+43*y+43*z ≤ 52*k) :
    AmountsI k x y z a b c := by
  by_cases s0 : 3311*x+5676*y ≤ 4902*z
  · exact sizesIL k x y z a b c qa qb qc xy yz reg s0
  by_cases s1 : 43*x+516*y+516*z ≤ 492*k
  · by_cases s2 : 215*x+817*z ≤ 946*y
    · exact sizesIRLL k x y z a b c qa qb qc xy yz reg s0 s1 s2
    by_cases s3 : 301*x+516*y+2064*z ≤ 1284*k
    · exact sizesIRLRL k x y z a b c qa qb qc xy yz reg s0 s1 s2 s3
    exact sizesIRLRR k x y z a b c qa qb qc xy yz reg s0 s1 s2 s3
  exact sizesIRR k x y z a b c qa qb qc xy yz reg s0 s1

/- Masks for P1, P2, P3, Q1, Q2, Q3 respectively.
   (21,24)  (9,21)  (14,26)  (16)  (1)  (2,8) -/
def AmountsII (k x y z a b c : Nat) : Prop :=
  ∃ x1 x2 y1 y2 z1 z2 c1 c2 : Nat,
    x1 + x2 = x ∧
    y1 + y2 = y ∧
    z1 + z2 = z ∧
    c1 + c2 = c ∧
    x1 + y1 + y2 + b ≤ budget k ∧
    z1 + z2 + c1 ≤ budget k ∧
    x1 + y2 + z1 ≤ budget k ∧
    x2 + y1 + z1 + z2 + c2 ≤ budget k ∧
    x1 + x2 + y2 + z2 + a ≤ budget k

set_option maxHeartbeats 1400000 in
private theorem sizesIIL (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 12*k ≤ 43*x ∧ 43*x+43*y ≤ 31*k ∧ 43*z ≤ 21*k)
    (_s0 : 387*x+387*y ≤ 132*k+301*z)
    : AmountsII k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 5418*n+q ≤ p+2709 ∧ p < 5418*n+q+2709 :=
    ⟨(p-q+2709)/5418, by omega⟩
  obtain ⟨x1,hx1⟩ := rnd (4644*x+4816*z) (966*k+4644*y) (by grind)
  obtain ⟨x2,hx2⟩ := difference x1 x (by grind)
  obtain ⟨y1,hy1⟩ := rnd (558*k+3870*x) (1806*z) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd (840*k+2408*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨c1,hc1⟩ := rnd (2658*k) (774*x+774*y+1204*z) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 c (by grind)
  have upper : 34*k+86 < 43*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,c1,c2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

set_option maxHeartbeats 1400000 in
private theorem sizesIIR (k x y z a b c : Nat)
    (_qa : a+y+z = k) (_qb : b+x+z = k) (_qc : c+x+y = k) (_xy : x ≤ y) (_yz : y ≤ z)
    (_reg : 12*k ≤ 43*x ∧ 43*x+43*y ≤ 31*k ∧ 43*z ≤ 21*k)
    (_s0 : ¬ (387*x+387*y ≤ 132*k+301*z))
    : AmountsII k x y z a b c := by
  have rnd (p q : Nat) (h : q ≤ p) :
      ∃ n : Nat, 6622*n+q ≤ p+3311 ∧ p < 6622*n+q+3311 :=
    ⟨(p-q+3311)/6622, by omega⟩
  obtain ⟨x1,hx1⟩ := rnd (6622*x+5418*z) (1386*k+5418*y) (by grind)
  obtain ⟨x2,hx2⟩ := difference x1 x (by grind)
  obtain ⟨y1,hy1⟩ := rnd (1122*k+3784*x) (1634*y+1204*z) (by grind)
  obtain ⟨y2,hy2⟩ := difference y1 y (by grind)
  obtain ⟨z1,hz1⟩ := rnd (264*k+2838*x+1634*y+1204*z) (0) (by grind)
  obtain ⟨z2,hz2⟩ := difference z1 z (by grind)
  obtain ⟨c1,hc1⟩ := rnd (6622*k) (6622*x+6622*y) (by grind)
  obtain ⟨c2,hc2⟩ := difference c1 c (by grind)
  have upper : 34*k+86 < 43*(budget k+1) := by unfold budget; omega
  refine ⟨x1,x2,y1,y2,z1,z2,c1,c2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals grind

theorem amountsII (k x y z a b c : Nat)
    (qa : a+y+z = k) (qb : b+x+z = k) (qc : c+x+y = k) (xy : x ≤ y) (yz : y ≤ z)
    (reg : 12*k ≤ 43*x ∧ 43*x+43*y ≤ 31*k ∧ 43*z ≤ 21*k) :
    AmountsII k x y z a b c := by
  by_cases s0 : 387*x+387*y ≤ 132*k+301*z
  · exact sizesIIL k x y z a b c qa qb qc xy yz reg s0
  exact sizesIIR k x y z a b c qa qb qc xy yz reg s0

end Eight
