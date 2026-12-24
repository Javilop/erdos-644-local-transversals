import FiniteSets
import Spectrum

/-! The two-cap rule is constructed from actual finite edges. -/
namespace Nine
open LocalPairs

variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}

def budget (k : Nat) := 33*k/46 + 2

def pairSizes (H : List α → Prop) (p : Nat) : Prop :=
  ∃ A B, H A ∧ H B ∧ p = 46 * ov A B

def Profiles9 (H : List α → Prop) (k : Nat) : Prop :=
  ∀ A B D, H A → H B → H D → Empty3 A B D → ∀ x y z,
    Sorts (46 * ov A B) (46 * ov A D) (46 * ov B D) x y z → ¬ bad9 k x y z

theorem sorted (p a b : Nat) : ∃ x y z, Sorts p a b x y z := by
  by_cases pa : p ≤ a
  · by_cases ab : a ≤ b
    · exact ⟨p, a, b, pa, ab, .inl ⟨rfl,rfl,rfl⟩⟩
    by_cases pb : p ≤ b
    · exact ⟨p, b, a, pb, by omega, .inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    exact ⟨b, p, a, by omega, pa, .inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))⟩
  by_cases pb : p ≤ b
  · exact ⟨a, p, b, by omega, pb, .inr (.inr (.inl ⟨rfl,rfl,rfl⟩))⟩
  by_cases ab : a ≤ b
  · exact ⟨a, b, p, ab, by omega, .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))))⟩
  exact ⟨b, a, p, by omega, by omega, .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩))))⟩

theorem feasible (U : Uniform H k) {A B D : List α} (ha : H A) (hb : H B)
    (hd : H D) (h : Empty3 A B D) {x y z : Nat}
    (order : Sorts (46 * ov A B) (46 * ov A D) (46 * ov B D) x y z) :
    y + z ≤ 46 * k := by
  obtain ⟨na,la⟩ := U A ha
  obtain ⟨nb,lb⟩ := U B hb
  obtain ⟨nd,ld⟩ := U D hd
  have a := two_in_one na h
  have b := two_in_one (B:=A) (C:=D) nb (fun t v u w => h t u v w)
  have d := two_in_one (B:=A) (C:=B) nd (fun t w u v => h t u v w)
  rw [ov_comm nb na] at b
  rw [ov_comm nd na, ov_comm nd nb] at d
  rcases order.2.2 with _|_|_|_|_|_ <;> omega

/-- Produce the third edge by excluding the whole intersection and two prefixes. -/
theorem buildSpectrum (U : Uniform H k) (av : Avoid H (budget k))
    (profiles : Profiles9 H k) :
    Spectrum (46*k) (33*k) (bad9 k) (pairSizes H) := by
  rintro p ⟨A,B,ha,hb,rfl⟩ u v hu hv hs
  obtain ⟨na,la⟩ := U A ha
  obtain ⟨nb,lb⟩ := U B hb
  have le := ov_le A B
  obtain ⟨i,j,_,_,cost,ci,cj⟩ := round9 k (ov A B) u v
    (by omega) (by omega) (by omega) (by omega)
  let S := (both A B ++ (diff A B).take i) ++ (diff B A).take j
  have small : S.length ≤ budget k := by
    simp only [S, budget, List.length_append, List.length_take]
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
  obtain ⟨x,y,z,order⟩ := sorted (46 * ov A B) (46 * ov A D) (46 * ov B D)
  exact ⟨46 * ov A D, 46 * ov B D, x, y, z, ⟨A,D,ha,hd,rfl⟩, ⟨B,D,hb,hd,rfl⟩,
    by omega, by omega, order, feasible U ha hb hd empty order,
    profiles A B D ha hb hd empty x y z order⟩

def Gap (H : List α → Prop) (k : Nat) : Prop :=
  ∀ A B, H A → H B → 46 * ov A B < 11*k ∨ 24*k < 46 * ov A B

theorem gap (U : Uniform H k) (av : Avoid H (budget k)) (profiles : Profiles9 H k) :
    Gap H k :=
  fun A B ha hb => gap9 (buildSpectrum U av profiles) _ ⟨A,B,ha,hb,rfl⟩

end Nine
