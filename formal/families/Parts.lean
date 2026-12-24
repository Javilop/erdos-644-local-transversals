import Triples

namespace LocalCover
variable {α : Type}

theorem pieces2 (E : List α) (a b : Nat)
    (h : a+b = E.length) :
    ∃ A B : List α,
      A.length = a ∧ B.length = b ∧
      E = A ++ B := by
  exact ⟨E.take a, E.drop a, List.length_take_of_le (by omega),
    by rw [List.length_drop]; omega, (List.take_append_drop a E).symm⟩

theorem pieces3 (E : List α) (a b c : Nat)
    (h : a+b+c = E.length) :
    ∃ A B C : List α,
      A.length = a ∧ B.length = b ∧ C.length = c ∧
      E = A ++ B ++ C := by
  obtain ⟨T,C,ht,hc,eq⟩ := pieces2 E (a+b) c h
  obtain ⟨A,B,ha,hb,et⟩ := pieces2 T a b ht.symm
  exact ⟨A,B,C,ha,hb,hc,by rw [eq,et]⟩

theorem pieces4 (E : List α) (a b c d : Nat)
    (h : a+b+c+d = E.length) :
    ∃ A B C D : List α,
      A.length = a ∧ B.length = b ∧ C.length = c ∧ D.length = d ∧
      E = A ++ B ++ C ++ D := by
  obtain ⟨T,D,ht,hd,eq⟩ := pieces2 E (a+b+c) d h
  obtain ⟨A,B,C,ha,hb,hc,et⟩ := pieces3 T a b c ht.symm
  exact ⟨A,B,C,D,ha,hb,hc,hd,by rw [eq,et]⟩

end LocalCover
