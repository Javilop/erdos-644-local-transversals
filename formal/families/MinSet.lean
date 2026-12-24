import Family

namespace LocalCover
open Nine
variable {α : Type} [DecidableEq α]

theorem least_true {p : Nat → Prop} (existence : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n,h⟩ := existence
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases least : ∀ m, p m → n ≤ m
    · exact ⟨n,h,least⟩
    apply Classical.byContradiction
    intro no
    apply least
    intro m hm
    exact Nat.le_of_not_gt (fun lt => no (ih m lt hm))

theorem ov_sub {S A B : List α} (ns : S.Nodup) (sub : S ⊆ A) (miss : Apart S B) :
    S.length ≤ (diff A B).length :=
  ns.length_le_of_subset (fun x hx => mem_diff.mpr ⟨sub hx,miss x hx⟩)

theorem sub_count {A B : List α} (nb : B.Nodup) (sub : B ⊆ A) :
    B.length ≤ ov A B := by
  exact nb.length_le_of_subset fun _ h => mem_both.mpr ⟨sub h,h⟩

theorem ov_of_sub {A B : List α} (na : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A) :
    ov A B = B.length := by
  have ab := ov_comm na nb
  have le := ov_le B A
  have lo := sub_count nb sub
  omega

theorem lone_bound {A B C : List α} (na : A.Nodup) :
    (lone A B C).length + ov A B + ov A C ≤ A.length + ov A (both B C) := by
  have sub : both A C ⊆ both (diff A B) C ++ both A (both B C) := by
    intro x h
    obtain ⟨a,c⟩ := mem_both.mp h
    apply List.mem_append.mpr
    by_cases b : x ∈ B
    · exact .inr (mem_both.mpr ⟨a,mem_both.mpr ⟨b,c⟩⟩)
    exact .inl (mem_both.mpr ⟨mem_diff.mpr ⟨a,b⟩,c⟩)
  have size : ov A C ≤ ov (diff A B) C + ov A (both B C) := by
    simpa only [ov,List.length_append] using (clean_both na C).length_le_of_subset sub
  have e1 := partition A B
  have e2 := partition (diff A B) C
  unfold lone
  omega

end LocalCover
