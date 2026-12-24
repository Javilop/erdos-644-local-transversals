import EightFour

namespace Eight
open Nine LocalCover
variable {α : Type} [DecidableEq α] {X Y R : List α} {k : Nat}

/-- Room left after the transfer. The number s counts the outside points in
A ∩ Z missing W. Those are already in the third bin. -/
theorem room (k b x y z w s i v q : Nat)
    (lo : 22*k < 43*b) (hi : 43*b ≤ 26*k)
    (ax : 43*x < 8*k) (ay : 43*y < 8*k) (az : 43*z < 8*k) (aw : 43*w < 8*k)
    (si : s + i ≤ z) (total : 43*v + 4*(43*b) ≤ 138*k)
    (sub : s ≤ v) (eq : q = b+w+s-budget k) :
    q+b ≤ 2*portion k ∧ b-q+w+s ≤ budget k ∧
    x+q+(if q=0 then 0 else i)+k ≤ budget k + b ∧ y+k ≤ budget k + b ∧
    x+q+(if q=0 then 0 else i)+y+(v-s) ≤ 2*budget k := by
  unfold budget at eq ⊢
  unfold portion
  by_cases h : q = 0 <;> simp only [h,ite_true,ite_false] <;> omega

/-- All remaining points are outside X ∩ Y. Give the points of Y to bin one,
those of X to bin two and split the rest using available space. -/
theorem split_two (nx : X.Nodup) (ny : Y.Nodup) (lx : X.length = k) (ly : Y.length = k)
    (nr : R.Nodup) (out : Apart R (both X Y)) (L M : List α) (t : Nat)
    (one : L.length + k ≤ t + ov X Y) (two : M.length + k ≤ t + ov X Y)
    (total : L.length + M.length + R.length ≤ 2*t) :
    ∃ B C : List α, B.length ≤ t ∧ C.length ≤ t ∧ L ⊆ B ∧ M ⊆ C ∧
      ∀ x, x ∈ R → (x ∈ B ∧ x ∉ X) ∨ (x ∈ C ∧ x ∉ Y) := by
  have empty : Empty3 R X Y := fun x r a b => out x r (mem_both.mpr ⟨a,b⟩)
  have f1 : both R Y ⊆ diff Y X := by
    intro x h
    obtain ⟨r,b⟩ := mem_both.mp h
    exact mem_diff.mpr ⟨b,fun a => empty x r a b⟩
  have f2 : both R X ⊆ diff X Y := by
    intro x h
    obtain ⟨r,a⟩ := mem_both.mp h
    exact mem_diff.mpr ⟨a,empty x r a⟩
  have n1 := (clean_both nr Y).length_le_of_subset f1
  have n2 := (clean_both nr X).length_le_of_subset f2
  have px := partition X Y
  have py := partition Y X
  rw [ov_comm ny nx] at py
  have len := lone_count nr empty
  unfold ov at len
  let j := t - (L.length + (both R Y).length)
  let B := L ++ both R Y ++ (lone R X Y).take j
  let C := M ++ both R X ++ (lone R X Y).drop j
  refine ⟨B,C,?_,?_,fun _ h => by simp [B,h],fun _ h => by simp [C,h],?_⟩
  · simp only [B,List.length_append,List.length_take,j]; omega
  · simp only [C,List.length_append,List.length_drop,j]; omega
  · intro x r
    by_cases b : x ∈ Y
    · exact .inl ⟨by simp [B,b,r],fun a => empty x r a b⟩
    by_cases a : x ∈ X
    · exact .inr ⟨by simp [C,a,r],b⟩
    have e : x ∈ lone R X Y := mem_lone.mpr ⟨⟨r,a⟩,b⟩
    rw [← List.take_append_drop j (lone R X Y)] at e
    rcases List.mem_append.mp e with e|e
    · exact .inl ⟨by simp [B,e],a⟩
    exact .inr ⟨by simp [C,e],b⟩

end Eight
