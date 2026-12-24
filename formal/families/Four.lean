import Classes
import Hall

namespace Nine
open Bin

variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}

def fourList (B : Bin → List α) := [B b0, B b1, B b2, B b3]

omit [DecidableEq α] in
theorem mem_four {B : Bin → List α} {A : List α} :
    A ∈ fourList B ↔ ∃ i, A = B i := by
  simp only [fourList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨b0,rfl⟩
    · exact ⟨b1,rfl⟩
    · exact ⟨b2,rfl⟩
    · exact ⟨b3,rfl⟩
  rintro ⟨i,rfl⟩
  cases i <;> simp

theorem four_edges (U : Uniform H k) (av : Avoid H (budget k))
    (profiles : Profiles9 H k) :
    ∃ (A : List α) (B : Bin → List α), H A ∧ (∀ i, H (B i)) ∧
      (∀ i, 46 * ov A (B i) < 11*k) ∧ (∀ i j, Close k (B i) (B j)) ∧
      ∀ x, ∃ i, x ∉ B i := by
  obtain ⟨A,F,ha,sub,far,near,hard⟩ := hard_class U av profiles
  obtain ⟨X,hx⟩ := avoid_nonempty hard
  obtain ⟨Y,hy,miss⟩ := hard (X.take (third k)) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  obtain ⟨nx,lx⟩ := U X (sub X hx)
  have size := ov_bound_of_apart (clean_take nx (third k)) (List.take_subset _ X) miss
  rw [List.length_take] at size
  have rest : ((both X Y).drop (third k)).length ≤ third k := by
    unfold ov third at size
    rw [List.length_drop]
    unfold third
    omega
  obtain ⟨Z,hz,mz⟩ := hard ((both X Y).take (third k)) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  obtain ⟨W,hw,mw⟩ := hard _ rest
  let B : Bin → List α
    | b0 => X
    | b1 => Y
    | b2 => Z
    | b3 => W
  have each : ∀ i, F (B i) := by
    intro i
    cases i
    · exact hx
    · exact hy
    · exact hz
    · exact hw
  have edges (i : Bin) : H (B i) := sub _ (each i)
  refine ⟨A,B,ha,edges,fun i => far_small (gap U av profiles) ha (edges i) (far _ (each i)),
    fun i j => near _ _ (each i) (each j),?_⟩
  intro x
  by_cases a : x ∈ X
  · by_cases b : x ∈ Y
    · have h := mem_both.mpr ⟨a,b⟩
      rw [← List.take_append_drop (third k) (both X Y)] at h
      rcases List.mem_append.mp h with h|h
      · exact ⟨b2,mz _ h⟩
      · exact ⟨b3,mw _ h⟩
    · exact ⟨b1,b⟩
  exact ⟨b0,a⟩

end Nine
