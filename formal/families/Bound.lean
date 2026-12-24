import Charges

namespace Nine
open Bin

variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}

theorem four_trap (U : Uniform H k) (loc : Local9 H) (av : Avoid H (budget k))
    (profiles : Profiles9 H k) : False := by
  obtain ⟨A,B,ha,edges,traces,near,absent⟩ := four_edges U av profiles
  obtain ⟨V,nv,_,mem⟩ := clean (B b0 ++ B b1 ++ B b2 ++ B b3)
  have union (x : α) : x ∈ V ↔ ∃ i, x ∈ B i := by
    rw [mem]
    simp only [List.mem_append]
    constructor
    · rintro (((h|h)|h)|h)
      · exact ⟨b0,h⟩
      · exact ⟨b1,h⟩
      · exact ⟨b2,h⟩
      · exact ⟨b3,h⟩
    rintro ⟨i,h⟩
    cases i <;> simp [h]
  obtain ⟨T,capacity,placed⟩ := assign
    (hall_four U B nv edges near (fun x => (union x).mp) absent)
  let bins := fun i => both A (B i) ++ T i
  have bounded (i : Bin) : (bins i).length ≤ budget k := by
    have seed := traces i
    have extra := capacity i
    unfold ov at seed
    unfold spare at extra
    simp only [bins,budget,List.length_append]
    omega
  have pair (x y : α) (hx : x ∈ A) (hit : ∀ i, PairHits x y (B i)) :
      ∃ S, S ∈ fourList bins ∧ x ∈ S ∧ y ∈ S := by
    obtain ⟨j,hj⟩ := absent x
    have yv : y ∈ V := (union y).mpr ⟨j,(hit j).resolve_left hj⟩
    obtain ⟨i,hy,miss⟩ := placed _ yv
    have xb := (hit i).resolve_right miss
    exact ⟨bins i,mem_four.mpr ⟨i,rfl⟩,
      List.mem_append.mpr (.inl (mem_both.mpr ⟨hx,xb⟩)),List.mem_append.mpr (.inr hy)⟩
  apply no_bin_cover loc av (A :: fourList B) (fourList bins) (by simp) (by simp [fourList])
  · intro E he
    rcases List.mem_cons.mp he with rfl|he
    · exact ha
    obtain ⟨i,rfl⟩ := mem_four.mp he
    exact edges i
  · intro S hs
    obtain ⟨i,rfl⟩ := mem_four.mp hs
    exact bounded i
  · intro x y hit
    have all (i : Bin) := hit (B i) (List.mem_cons.mpr (.inr (mem_four.mpr ⟨i,rfl⟩)))
    rcases hit A (by simp) with h|h
    · exact pair x y h all
    obtain ⟨S,hs,hy,hx⟩ := pair y x h (fun i => (all i).symm)
    exact ⟨S,hs,hx,hy⟩

theorem bound_of_six (U : Uniform H k) (loc : Local9 H) (six : SixBins α k) :
    Cover H (budget k) := by
  apply Classical.byContradiction
  intro no
  have av := avoid_of_no_cover no
  exact four_trap U loc av (profiles_of_six U loc av six)

end Nine
