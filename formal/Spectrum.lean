/-!
Arithmetic core for the three spectrum lemmas. Units are multiplied by k.
A Spectrum is allowed to be empty. Its substantive hypothesis is closure
under the two exclusions, with a returned *sorted* feasible profile.
This file does not establish that hypothesis for a set family.
-/
namespace LocalPairs

/-- All six orderings, including ties. -/
def Sorts (p a b x y z : Nat) : Prop :=
  x ≤ y ∧ y ≤ z ∧
  ((x=p ∧ y=a ∧ z=b) ∨ (x=p ∧ y=b ∧ z=a) ∨
   (x=a ∧ y=p ∧ z=b) ∨ (x=b ∧ y=p ∧ z=a) ∨
   (x=a ∧ y=b ∧ z=p) ∨ (x=b ∧ y=a ∧ z=p))

/-- Doubled caps allow halves. N is one edge, C the exclusion budget,
in scaled integer units. `bad` describes the excluded table regions. -/
def Spectrum (N C : Nat) (bad : Nat → Nat → Nat → Prop) (s : Nat → Prop) : Prop :=
  ∀ p, s p → ∀ u v : Nat,
    2*p + u ≤ 2*N → 2*p + v ≤ 2*N → 2*p + u + v + 2*C = 4*N →
    ∃ a b x y z : Nat, s a ∧ s b ∧ 2*a ≤ u ∧ 2*b ≤ v ∧
      Sorts p a b x y z ∧ y+z ≤ N ∧ ¬ bad x y z

/-- Consequences of a permissible call to the two-exclusion rule. -/
theorem query {N C p u v : Nat} {s : Nat → Prop} {bad : Nat → Nat → Nat → Prop}
    (h : Spectrum N C bad s) (hp : s p)
    (hu : 2*p + u ≤ 2*N) (hv : 2*p + v ≤ 2*N)
    (hs : 2*p + u + v + 2*C = 4*N) :
    ∃ x y z, s x ∧ s y ∧ s z ∧ x ≤ y ∧ y ≤ z ∧ y+z ≤ N ∧
      x+y+z+C ≤ 2*N ∧ (x=p ∨ y=p ∨ z=p) ∧
      2*x ≤ u ∧ 2*y ≤ max u v ∧ 2*z ≤ max (2*p) (max u v) ∧
      2*(x+y) ≤ 2*p+u ∧ 2*(y+z) ≤ max (2*p+max u v) (u+v) ∧
      (y=p → 2*z ≤ max u v) ∧ ¬ bad x y z := by
  obtain ⟨a,b,x,y,z,ha,hb,hau,hbv,⟨hxy,hyz,order⟩,hsz,hbad⟩ := h p hp u v hu hv hs
  have hh : s x ∧ s y ∧ s z := by
    rcases order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> exact ⟨by assumption,by assumption,by assumption⟩
  refine ⟨x,y,z,hh.1,hh.2.1,hh.2.2,hxy,hyz,hsz,?_,?_,?_,?_,?_,?_,?_,?_,hbad⟩
  all_goals omega

def bad8 (k x y z : Nat) : Prop :=
  (x ≤ 12*k ∧ x+z ≤ 34*k ∧ y+z ≤ 41*k ∧ z ≤ 22*k ∧ x+y+z ≤ 52*k) ∨
  (12*k ≤ x ∧ x+y ≤ 31*k ∧ z ≤ 21*k)

def bad9 (k _x y z : Nat) : Prop :=
  (y ≤ 13*k ∧ z ≤ 24*k) ∨
  (13*k ≤ y ∧ z ≤ 23*k ∧ 3*y+2*z ≤ 100*k)

def bad10 (k x y z : Nat) : Prop :=
  z ≤ 101*k ∧ x+y+z ≤ 199*k ∧
   (y ≤ 50*k ∨ (50*k ≤ y ∧ y ≤ x+58*k ∧ 2*x+9*y ≤ 771*k) ∨
   (58*k ≤ y ∧ y ≤ 65*k ∧ x+58*k ≤ y ∧ y+2*z ≤ 199*k))

theorem gap8 {k : Nat} {s : Nat → Prop} (h : Spectrum (43*k) (34*k) (bad8 k) s) :
    ∀ p, s p → p < 8*k ∨ 22*k < p := by
  have one : ∀ p, s p → ¬ (11*k ≤ p ∧ p ≤ 20*k) := by
    intro p hp ⟨h₁,h₂⟩
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=62*k-2*p) (v:=42*k) h hp (by omega) (by omega) (by omega)
    unfold bad8 at hb
    omega
  have two : ∀ p, s p → ¬ (11*k ≤ p ∧ p ≤ 21*k) := by
    intro p hp ⟨h₁,h₂⟩
    have := one p hp
    have h₃ : 20*k < p := by omega
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=22*k) (v:=82*k-2*p) h hp (by omega) (by omega) (by omega)
    unfold bad8 at hb
    omega
  have three : ∀ p, s p → ¬ (11*k ≤ p ∧ p ≤ 22*k) := by
    intro p hp ⟨h₁,h₂⟩
    have ht₀ := two p hp
    have h₃ : 21*k < p := by omega
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=52*k-p) (v:=52*k-p) h hp (by omega) (by omega) (by omega)
    unfold bad8 at hb
    have hx' := two x hx
    have hy' := two y hy
    omega
  intro p hp
  by_cases e : p < 8*k ∨ 22*k < p
  · exact e
  · have forbidden := three p hp
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=52*k-p) (v:=52*k-p) h hp (by omega) (by omega) (by omega)
    unfold bad8 at hb
    have hx' := three x hx
    have hy' := three y hy
    have hz' := three z hz
    omega

theorem gap9 {k : Nat} {s : Nat → Prop} (h : Spectrum (46*k) (33*k) (bad9 k) s) :
    ∀ p, s p → p < 11*k ∨ 24*k < p := by
  have one : ∀ p, s p → ¬ (19*k ≤ p ∧ p ≤ 21*k) := by
    intro p hp ⟨h₁,h₂⟩
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=38*k) (v:=80*k-2*p) h hp (by omega) (by omega) (by omega)
    unfold bad9 at hb
    omega
  have two : ∀ p, s p → ¬ (19*k ≤ p ∧ p ≤ 23*k) := by
    intro p hp ⟨h₁,h₂⟩
    have := one p hp
    have h₃ : 21*k < p := by omega
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=59*k-p) (v:=59*k-p) h hp (by omega) (by omega) (by omega)
    unfold bad9 at hb
    omega
  have three : ∀ p, s p → ¬ (13*k ≤ p ∧ p ≤ 23*k) := by
    intro p hp ⟨h₁,h₂⟩
    have ht₀ := two p hp
    have h₃ : p < 19*k := by omega
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=59*k-p) (v:=59*k-p) h hp (by omega) (by omega) (by omega)
    unfold bad9 at hb
    have hz' := two z hz
    omega
  intro p hp
  by_cases e : p < 11*k ∨ 24*k < p
  · exact e
  · have forbidden := three p hp
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=59*k-p) (v:=59*k-p) h hp (by omega) (by omega) (by omega)
    unfold bad9 at hb
    have hy' := three y hy
    omega

theorem gap10 {k : Nat} {s : Nat → Prop} (h : Spectrum (150*k) (101*k) (bad10 k) s) :
    ∀ p, s p → p < 11*k ∨ (65*k < p ∧ p < 69*k) ∨ 101*k < p := by
  have one : ∀ p, s p → ¬ (28*k ≤ p ∧ p ≤ 58*k) := by
    intro p hp ⟨h₁,h₂⟩
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=140*k) (v:=258*k-2*p) h hp (by omega) (by omega) (by omega)
    unfold bad10 at hb
    omega
  have two : ∀ p, s p → ¬ (17*k ≤ p ∧ p ≤ 65*k) := by
    intro p hp ⟨h₁,h₂⟩
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=199*k-p) (v:=199*k-p) h hp (by omega) (by omega) (by omega)
    unfold bad10 at hb
    have hx' := one x hx
    have H : y > x + 58*k := by omega
    have J : y+2*z ≤ 199*k := by omega
    omega
  have three : ∀ p, s p → ¬ (69*k ≤ p ∧ p ≤ 101*k) := by
    intro p hp ⟨h₁,h₂⟩
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=199*k-p) (v:=199*k-p) h hp (by omega) (by omega) (by omega)
    unfold bad10 at hb
    have hy' := two y hy
    omega
  intro p hp
  by_cases e : p < 11*k ∨ (65*k < p ∧ p < 69*k) ∨ 101*k < p
  · exact e
  · have h₁ := two p hp
    have h₂ := three p hp
    have h₃ : p < 17*k := by omega
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hN,hs,hp',hu,hv,ht,hl,hr,hm,hb⟩ :=
      query (u:=199*k-p) (v:=199*k-p) h hp (by omega) (by omega) (by omega)
    unfold bad10 at hb
    have hx' := one x hx
    have hy' := three y hy
    have H : y > x + 58*k := by omega
    omega

/- The actual two ceilings in numbers of points, with p now unscaled.
If a third edge avoids the chosen points, its two overlaps have the requested caps. -/
theorem round8 (k p u v : Nat) (hp : p ≤ k)
    (hu : 86*p + u ≤ 86*k) (hv : 86*p + v ≤ 86*k)
    (hs : 86*p + u + v + 68*k = 172*k) :
    ∃ a b : Nat, a ≤ k-p ∧ b ≤ k-p ∧ p+a+b ≤ 34*k/43+2 ∧
      86*(k-p-a) ≤ u ∧ 86*(k-p-b) ≤ v := by
  refine ⟨(86*(k-p)-u+85)/86, (86*(k-p)-v+85)/86, ?_⟩
  omega

theorem round9 (k p u v : Nat) (hp : p ≤ k)
    (hu : 92*p + u ≤ 92*k) (hv : 92*p + v ≤ 92*k)
    (hs : 92*p + u + v + 66*k = 184*k) :
    ∃ a b : Nat, a ≤ k-p ∧ b ≤ k-p ∧ p+a+b ≤ 33*k/46+2 ∧
      92*(k-p-a) ≤ u ∧ 92*(k-p-b) ≤ v := by
  refine ⟨(92*(k-p)-u+91)/92, (92*(k-p)-v+91)/92, ?_⟩
  omega

theorem round10 (k p u v : Nat) (hp : p ≤ k)
    (hu : 300*p + u ≤ 300*k) (hv : 300*p + v ≤ 300*k)
    (hs : 300*p + u + v + 202*k = 600*k) :
    ∃ a b : Nat, a ≤ k-p ∧ b ≤ k-p ∧ p+a+b ≤ 101*k/150+2 ∧
      300*(k-p-a) ≤ u ∧ 300*(k-p-b) ≤ v := by
  refine ⟨(300*(k-p)-u+299)/300, (300*(k-p)-v+299)/300, ?_⟩
  omega

/-- The nontrivial transfer in the eight-edge proof, in units scaled by k. -/
theorem transfer8 (k b a : Nat) (hb' : b ≤ 26*k) (ha : a ≤ 16*k)
    (h : 34*k ≤ b+a) :
    let q := b+a-34*k
    q ≤ 34*k-b ∧ (44*k-b)+8*k+(16*k-a)+q ≤ 34*k ∧
    43*k-b ≤ 44*k-b ∧ 43*k ≤ 44*k-b+26*k ∧
    138*k-4*b-(2*a-16*k) ≤ 44*k-b+26*k := by
  dsimp only
  omega

theorem standard8 (k b a : Nat) (hb : 22*k ≤ b) (hb' : b ≤ 26*k)
    (h : b+a ≤ 34*k) :
    43*k-b ≤ 26*k ∧
    138*k-4*b-(2*a-16*k) ≤ 52*k+(34*k-b-a) := by
  omega

/-- Uniform capacity for the four bins, derived from the trace bounds. -/
theorem capacities9 (k s u v : Nat) (hu : u ≤ 11*k) (hv : v+4*24*k ≤ 4*46*k)
    (hs : 2*(s-22*k) ≤ s) :
    u+22*k ≤ 33*k ∧ s ≤ 2*(22*k) ∧ 46*k ≤ 3*(22*k) ∧ v ≤ 4*(22*k) := by
  omega

/-- Both bins with a quarter and bins with a half and three quarters. -/
theorem diagonals10 (k p w x y : Nat) (hp : p ≤ 11*k) (hw : w ≤ 11*k)
    (hx : x ≤ 69*k) (hy : y ≤ 69*k) :
    12*x+3*y+12*w+4*p ≤ 12*(101*k) ∧
    6*x+9*y+12*w+4*p ≤ 12*(101*k) := by
  omega

theorem total10 (k s t w : Nat) (hs : s ≤ 276*k) (hst : s ≤ 160*k+t)
    (hw : w ≤ 11*k) :
    4*(300*k+s+3*w) ≤ 4*(6*101*k)+t := by
  omega

end LocalPairs
