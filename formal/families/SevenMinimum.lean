import SevenBounded
import SevenMiddle

namespace Seven
open LocalCover Nine LocalPairs
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k x y : Nat}
variable {B C E F : List α}

def MinMid (H : List α → Prop) (k x y : Nat) : Prop :=
  ∀ a b c, Realized H a b c → c ≤ b → b ≤ a → 261*a ≤ 118*k →
    y ≤ b ∧ (b=y → x ≤ a)

theorem min_mid (ct : Counter H k) :
    ∃ B C E, Tri H B C E ∧ ov C E ≤ ov B C ∧ ov B C ≤ ov B E ∧
      261*ov B E ≤ 118*k ∧ MinMid H k (ov B E) (ov B C) := by
  obtain ⟨p,q,r,h,l,m,u⟩ := bounded ct
  obtain ⟨u,⟨v,w,real,wu,uv,small⟩,lo⟩ := least_true
    (p:=fun u => ∃ v w, Realized H v u w ∧ w ≤ u ∧ u ≤ v ∧ 261*v ≤ 118*k)
    ⟨q,p,r,h,l,m,u⟩
  obtain ⟨_,⟨_,⟨B,C,E,g,rfl,rfl,rfl⟩,zy,yx,max⟩,next⟩ := least_true
    (p:=fun v => ∃ w, Realized H v u w ∧ w ≤ u ∧ u ≤ v ∧ 261*v ≤ 118*k)
    ⟨v,w,real,wu,uv,small⟩
  refine ⟨B,C,E,g,zy,yx,max,?_⟩
  intro a b c h cb ba s
  exact ⟨lo _ ⟨a,c,h,cb,ba,s⟩,by rintro rfl; exact next _ ⟨c,h,cb,ba,s⟩⟩

theorem min_pair (ct : Counter H k) (min : MinMid H k x y)
    (g : Tri H B C E) (b : 261*ov B C ≤ 118*k)
    (c : 261*ov B E ≤ 118*k) (e : 261*ov C E ≤ 118*k) :
    (y ≤ ov B C ∧ (y ≤ ov B E ∨ y ≤ ov C E)) ∨
      (y ≤ ov B E ∧ y ≤ ov C E) := by
  obtain ⟨p,q,r,h,ord⟩ := arrange ct g
  have cap : 261*p ≤ 118*k := by unfold Sorts at ord; omega
  have lo := (min p q r h ord.1 ord.2.1 cap).1
  unfold Sorts at ord
  omega

theorem guard (ct : Counter H k) (min : MinMid H k x (ov B C))
    (large : 59*k < 174*ov B C) (le : ov B C ≤ x) (hi : 261*x ≤ 118*k)
    (g : Tri H B C F) (bf : ov B F < x)
    (lim : 87*(ov B C+ov B F+ov C F) ≤ 104*k) : x ≤ ov C F := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,q,r,h,ord⟩ := arrange ct g
  have small : 261*p ≤ 118*k := by unfold Sorts at ord; omega
  obtain ⟨low,eq⟩ := min p q r h ord.1 ord.2.1 small
  have bothLarge : ov B C < ov B F ∧ ov B C < ov C F := by
    unfold Sorts at ord
    omega
  have s := star ct g (by omega) (by omega) (by omega)
  unfold deficit at s
  omega

theorem two_large (ct : Counter H k) (g : Tri H B C E)
    (b : 59*k < 174*ov B C) (e : 59*k < 174*ov C E)
    (size : 87*(ov B C+ov B E+ov C E) ≤ 104*k) :
    87*ov B E + 45*k < 87*(ov B C+ov C E) := by
  by_cases high : 87*ov B C ≤ 59*k ∧ 87*ov C E ≤ 59*k
  · have s := star ct g (by omega) high.1 high.2
    unfold deficit at s
    omega
  omega

def Gap (H : List α → Prop) (k y : Nat) :=
  ∀ B C, H B → H C → ov B C < y → 87*ov B C ≤ 28*k

theorem gap (ct : Counter H k) (min : MinMid H k x y)
    (large : 59*k < 174*y) (le : 261*y ≤ 118*k) :
    Gap H k y := by
  intro B C b c s
  apply Classical.byContradiction
  intro no
  obtain ⟨F,g,u,v⟩ := balanced ct b c (by omega)
  have both := min_pair ct min g (by omega) (by omega) (by omega)
  have ss := star ct g (by omega) (by omega) (by omega)
  unfold deficit at ss
  omega

structure Chosen (H : List α → Prop) (k : Nat) (B C E : List α) : Prop where
  good : Tri H B C E
  yz : ov C E ≤ ov B C
  xy : ov B C ≤ ov B E
  large : 59*k < 174*ov B C
  low : 87*(2*ov B E+ov B C) ≤ 101*k
  z : 87*ov C E + 45*k < 87*(ov B E+ov B C)
  min : MinMid H k (ov B E) (ov B C)

theorem chosen (ct : Counter H k) : ∃ B C E, Chosen H k B C E := by
  obtain ⟨B,C,E,g,yz,xy,bound,min⟩ := min_mid ct
  have large := middle ct g xy yz (by omega)
  obtain ⟨F,t,u,v⟩ := balanced ct g.bh g.ch (by omega)
  have low : 87*(2*ov B E+ov B C) ≤ 101*k := by
    apply Classical.byContradiction
    intro no
    have := guard ct min large xy bound t (by omega) (by omega)
    omega
  have ss := star ct g (by omega) (by omega) (by omega)
  unfold deficit at ss
  exact ⟨B,C,E,g,yz,xy,large,low,by omega,min⟩

end Seven
