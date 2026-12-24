import MoreSpectrum

namespace Ten
open Nine LocalCover LocalPairs
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}

theorem four (hk : 0 < k) (U : Uniform H k) (av : Avoid H (budget k))
    (ex : Profiles H k) :
    ∃ A B C D, H A ∧ H B ∧ H C ∧ H D ∧ Empty3 A B C ∧ Empty3 A B D ∧
      150 * ov C D < 11*k ∧ 150 * ov A C < 69*k ∧ 150 * ov A D < 69*k ∧
      150 * ov B C < 69*k ∧ 150 * ov B D < 69*k := by
  have g := gap U av ex
  obtain ⟨A,ha⟩ := avoid_nonempty av
  obtain ⟨na,la⟩ := U A ha
  have cap : (A.take (budget k)).length ≤ budget k := by
    rw [List.length_take]; exact Nat.min_le_left _ _
  obtain ⟨B,hb,miss⟩ := av _ cap
  have low : 150 * ov A B < 11*k := by
    have lhs := ov_bound_of_apart (clean_take na _) (List.take_subset _ A) miss
    rw [List.length_take] at lhs
    unfold budget at lhs
    have := g A B ha hb
    omega
  obtain ⟨i,j,_,_,cost,ci,cj⟩ := round10 k (ov A B)
    (199*k - 150*ov A B) (199*k - 150*ov A B) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨C,hc,abc,ac,bc⟩ := third_edge U av ha hb cost
  have acg := g A C ha hc
  have bcg := g B C hb hc
  have amax : 150*ov A C < 69*k := by omega
  have bmax : 150*ov B C < 69*k := by omega
  have lower : 65*k < 150*ov A C ∧ 65*k < 150*ov B C := by
    apply Classical.byContradiction
    intro small
    obtain ⟨x,y,z,ord⟩ := sorted (ov A B) (ov A C) (ov B C)
    apply ex A B C ha hb hc abc x y z ord
    unfold bad10
    unfold Sorts at ord
    omega
  obtain ⟨nc,lc⟩ := U C hc
  let T := C.take ((85*k+149)/150)
  have size : (both A B ++ T).length ≤ budget k := by
    simp only [T,budget,List.length_append,List.length_take]
    unfold ov at low
    omega
  obtain ⟨D,hd,avoid⟩ := av _ size
  have abd : Empty3 A B D := fun x a b => avoid x (by simp [a,b])
  have ct : Apart T D := fun x h => avoid x (List.mem_append.mpr (.inr h))
  have cd : 150*ov C D < 11*k := by
    have lhs := ov_bound_of_apart (clean_take nc _) (List.take_subset _ C) ct
    rw [List.length_take] at lhs
    have := g C D hc hd
    omega
  have small (E : List α) (he : H E) (high : 65*k < 150*ov E C) :
      150*ov E D < 69*k := by
    have sub : both E D ⊆ both C D ++ diff E C := by
      intro x hx
      obtain ⟨xe,xd⟩ := mem_both.mp hx
      apply List.mem_append.mpr
      by_cases h : x ∈ C
      · exact .inl (mem_both.mpr ⟨h,xd⟩)
      exact .inr (mem_diff.mpr ⟨xe,h⟩)
    obtain ⟨ne,le⟩ := U E he
    have lim : ov E D ≤ ov C D + (diff E C).length := by
      simpa only [ov,List.length_append] using (clean_both ne D).length_le_of_subset sub
    have eq := partition E C
    have := g E D he hd
    omega
  exact ⟨A,B,C,D,ha,hb,hc,hd,abc,abd,cd,amax,small A ha lower.1,bmax,small B hb lower.2⟩

end Ten
