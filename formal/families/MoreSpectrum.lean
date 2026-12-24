import EightBins
import TenBins

namespace LocalCover
open Nine LocalPairs
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k r t m : Nat}

def Excluded (H : List α → Prop) (bad : Nat → Nat → Nat → Prop) : Prop :=
  ∀ A B D, H A → H B → H D → Empty3 A B D → ∀ x y z,
    Sorts (ov A B) (ov A D) (ov B D) x y z → ¬ bad x y z

theorem excluded {bad : Nat → Nat → Nat → Prop}
    (U : Uniform H k) (loc : Local r H) (av : Avoid H t)
    (cert : Certificates m t k bad) (limit : 3 + m ≤ r) : Excluded H bad := by
  intro A B D ha hb hd empty x y z order fail
  obtain ⟨na,la⟩ := U A ha
  obtain ⟨nb,lb⟩ := U B hb
  obtain ⟨nd,ld⟩ := U D hd
  obtain ⟨bins,len,small,traps⟩ := trapped_triple cert na nb nd la lb ld empty order fail
  apply LocalCover.no_bin_cover loc av [A,B,D] bins (by simp) (by simp; omega) _ small traps
  simp [ha,hb,hd]

def sizes (m : Nat) (H : List α → Prop) (p : Nat) : Prop :=
  ∃ A B, H A ∧ H B ∧ p = m * ov A B

theorem scaled {p a b x y z : Nat} (order : Sorts p a b x y z) (n : Nat) :
    Sorts (n*p) (n*a) (n*b) (n*x) (n*y) (n*z) := by
  refine ⟨Nat.mul_le_mul_left n order.1, Nat.mul_le_mul_left n order.2.1,?_⟩
  rcases order.2.2 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp

theorem third_edge (U : Uniform H k) (av : Avoid H t) {A B : List α}
    (ha : H A) (hb : H B) {i j : Nat} (cost : ov A B + i + j ≤ t) :
    ∃ D, H D ∧ Empty3 A B D ∧ ov A D ≤ k - ov A B - i ∧ ov B D ≤ k - ov A B - j := by
  obtain ⟨na,la⟩ := U A ha
  obtain ⟨nb,lb⟩ := U B hb
  let S := (both A B ++ (diff A B).take i) ++ (diff B A).take j
  have small : S.length ≤ t := by
    simp only [S, List.length_append, List.length_take]
    unfold ov at cost
    omega
  obtain ⟨D,hd,miss⟩ := av S small
  have empty : Empty3 A B D := fun x a b =>
    miss x (by simp [S, a, b])
  have ax : ov A D ≤ A.length - ov A B - i := by
    apply ov_after_take na
    exact fun x hx => miss x (List.mem_append.mpr (.inl hx))
  have bx : ov B D ≤ B.length - ov B A - j := by
    apply ov_after_take nb
    intro x hx
    apply miss
    rcases List.mem_append.mp hx with hx|hx
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (mem_both.mpr (mem_both.mp hx).symm))))
    · exact List.mem_append.mpr (.inr hx)
  rw [ov_comm nb na] at bx
  exact ⟨D,hd,empty,la ▸ ax,lb ▸ bx⟩

end LocalCover

namespace Eight
open Nine LocalCover LocalPairs
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}

def Profiles (H : List α → Prop) (k : Nat) :=
  Excluded H (fun x y z => bad8 k (43*x) (43*y) (43*z))

theorem profiles (U : Uniform H k) (loc : Local 8 H) (av : Avoid H (budget k)) :
    Profiles H k := excluded U loc av (tables k) (by decide)

theorem spectrum (U : Uniform H k) (av : Avoid H (budget k)) (ex : Profiles H k) :
    Spectrum (43*k) (34*k) (bad8 k) (sizes 43 H) := by
  rintro p ⟨A,B,ha,hb,rfl⟩ u v hu hv hs
  have la := (U A ha).2
  have le := ov_le A B
  obtain ⟨i,j,_,_,cost,ci,cj⟩ := round8 k (ov A B) u v
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨D,hd,empty,ax,bx⟩ := third_edge U av ha hb cost
  obtain ⟨x,y,z,order⟩ := sorted (ov A B) (ov A D) (ov B D)
  have size := feasible U ha hb hd empty (scaled order 46)
  exact ⟨43 * ov A D, 43 * ov B D, 43*x, 43*y, 43*z,
    ⟨A,D,ha,hd,rfl⟩, ⟨B,D,hb,hd,rfl⟩, by omega, by omega, scaled order 43,
    by omega, ex A B D ha hb hd empty x y z order⟩

def Gap (H : List α → Prop) (k : Nat) : Prop :=
  ∀ A B, H A → H B → 43 * ov A B < 8*k ∨ 22*k < 43 * ov A B

theorem gap (U : Uniform H k) (av : Avoid H (budget k)) (ex : Profiles H k) :
    Gap H k :=
  fun A B ha hb => gap8 (spectrum U av ex) _ ⟨A,B,ha,hb,rfl⟩

end Eight

namespace Ten
open Nine LocalCover LocalPairs
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}

def Profiles (H : List α → Prop) (k : Nat) :=
  Excluded H (fun x y z => bad10 k (150*x) (150*y) (150*z))

theorem profiles (U : Uniform H k) (loc : Local 10 H) (av : Avoid H (budget k)) :
    Profiles H k := excluded U loc av (tables k) (by decide)

theorem spectrum (U : Uniform H k) (av : Avoid H (budget k)) (ex : Profiles H k) :
    Spectrum (150*k) (101*k) (bad10 k) (sizes 150 H) := by
  rintro p ⟨A,B,ha,hb,rfl⟩ u v hu hv hs
  have la := (U A ha).2
  have le := ov_le A B
  obtain ⟨i,j,_,_,cost,ci,cj⟩ := round10 k (ov A B) u v
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨D,hd,empty,ax,bx⟩ := third_edge U av ha hb cost
  obtain ⟨x,y,z,order⟩ := sorted (ov A B) (ov A D) (ov B D)
  have size := feasible U ha hb hd empty (scaled order 46)
  exact ⟨150 * ov A D, 150 * ov B D, 150*x, 150*y, 150*z,
    ⟨A,D,ha,hd,rfl⟩, ⟨B,D,hb,hd,rfl⟩, by omega, by omega, scaled order 150,
    by omega, ex A B D ha hb hd empty x y z order⟩

def Gap (H : List α → Prop) (k : Nat) : Prop :=
  ∀ A B, H A → H B → 150 * ov A B < 11*k ∨ (65*k < 150 * ov A B ∧ 150 * ov A B < 69*k) ∨
    101*k < 150 * ov A B

theorem gap (U : Uniform H k) (av : Avoid H (budget k)) (ex : Profiles H k) :
    Gap H k :=
  fun A B ha hb => gap10 (spectrum U av ex) _ ⟨A,B,ha,hb,rfl⟩

end Ten
