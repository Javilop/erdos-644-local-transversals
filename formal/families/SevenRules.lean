import SevenCore

namespace Seven
open LocalCover Nine
variable {α : Type}

theorem twoSlots (S : List α) (m a b : Nat)
    (u : a ≤ m) (v : b ≤ m) (w : a+b+S.length ≤ 2*m) :
    ∃ R T : List α, S = R ++ T ∧ a+R.length ≤ m ∧ b+T.length ≤ m := by
  refine ⟨S.take (m-a),S.drop (m-a),(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

theorem threeSlots (S : List α) (m a b c : Nat)
    (u : a ≤ m) (v : b ≤ m) (w : c ≤ m) (z : a+b+c+S.length ≤ 3*m) :
    ∃ R T U : List α, S = R ++ T ++ U ∧
      a+R.length ≤ m ∧ b+T.length ≤ m ∧ c+U.length ≤ m := by
  obtain ⟨T,U,eq,tl,ul⟩ := twoSlots (S.drop (m-a)) m b c v w (by rw [List.length_drop]; omega)
  refine ⟨S.take (m-a),T,U,?_,by rw [List.length_take]; omega,tl,ul⟩
  rw [List.append_assoc,← eq,List.take_append_drop]

/-- A fourth edge misses doubles Q and R. It meets the remaining double
exactly on T, leaving P, and the opposite private part exactly on A,
leaving U. The traces opposite Q and R are B and D. -/
def Forbidden (m : Nat) (T P Q R A U B D : List α) : Prop :=
  ∀ L M N : List α, L.length ≤ m → M.length ≤ m → N.length ≤ m →
    (∀ x y, (x ∈ T ∧ (y ∈ Q ∨ y ∈ R ∨ y ∈ A ∨ y ∈ U)) ∨
      (x ∈ P ∧ y ∈ A) ∨ (x ∈ Q ∧ y ∈ B) ∨ (x ∈ R ∧ y ∈ D) →
      (x ∈ L ∧ y ∈ L) ∨ (x ∈ M ∧ y ∈ M) ∨ (x ∈ N ∧ y ∈ N)) → False

/-- All tests are in whole points. p includes the trace h. -/
structure Rules (m p q r h a e b d : Nat) : Prop where
  plain : h = 0 → p+a ≤ m → q+b ≤ m → r+d ≤ m → False
  separate : h = 0 → p ≤ m → m ≤ p+a → p+a+q+b ≤ 2*m → p+a+r+d ≤ 2*m →
    3*p+2*a+q+b+r+d ≤ 4*m → False
  one : h+q+b ≤ m → h+r+d ≤ m → p+a ≤ m → 2*h+q+b+r+d+p+a+e ≤ 3*m → False
  two : q+r+h+d ≤ m → p+a ≤ m → q ≤ m → q+r+h+d+p+a+e ≤ 2*m →
    2*q+r+h+d+b ≤ 2*m → 2*q+r+h+d+p+a+e+b ≤ 3*m → False
  three : r+h+d ≤ m → p+a ≤ m → q+b ≤ m → r+h+d+p+a+q+e ≤ 2*m → False
  extra : p ≤ m → m ≤ p+a → p+a+h+q+b ≤ 2*m → p+a+h+r+d ≤ 2*m →
    h+q+b+r+d+3*p+2*a+e ≤ 4*m → False
  foldR : h+q+b ≤ m → p+r+d ≤ m → 2*p+r+d+a ≤ 2*m →
    h+q+b+2*p+r+d+a+e ≤ 3*m → False
  foldQ : h+r+d ≤ m → p+q+b ≤ m → 2*p+q+b+a ≤ 2*m →
    h+r+d+2*p+q+b+a+e ≤ 3*m → False
  freeR : d = 0 → h+q+b ≤ m → 2*p+a ≤ 2*m →
    h+q+b+2*p+r+a+e ≤ 3*m → False

set_option maxHeartbeats 1200000 in
theorem rules {m : Nat} {T P Q R A U B D : List α} (z : Forbidden m T P Q R A U B D) :
    Rules m (T.length+P.length) Q.length R.length T.length A.length U.length B.length D.length := by
  constructor
  · intro h p q r
    have et := List.eq_nil_of_length_eq_zero h
    apply z (P ++ A) (Q ++ B) (R ++ D)
    · rw [List.length_append]; omega
    · rw [List.length_append]; exact q
    · rw [List.length_append]; exact r
    simp only [et,List.not_mem_nil,List.mem_append]
    grind
  · intro h p pa q r all
    have et := List.eq_nil_of_length_eq_zero h
    let j := m-P.length
    obtain ⟨X,Y,eq,xx,yy⟩ := twoSlots P m (Q.length+B.length+(A.drop j).length)
      (R.length+D.length+(A.drop j).length) (by rw [List.length_drop]; unfold j; omega)
      (by rw [List.length_drop]; unfold j; omega) (by rw [List.length_drop]; unfold j; omega)
    apply z (P ++ A.take j) (Q ++ B ++ A.drop j ++ X) (R ++ D ++ A.drop j ++ Y)
    · rw [List.length_append,List.length_take]; unfold j; omega
    · simpa only [List.length_append] using xx
    · simpa only [List.length_append] using yy
    intro x y e
    have sp := split_test eq x
    have sa := split_at A j y
    simp only [et,List.not_mem_nil,List.mem_append] at e ⊢
    grind
  · intro l n p all
    obtain ⟨X,Y,Z,eq,xx,yy,zz⟩ := threeSlots U m (T.length+Q.length+B.length)
      (T.length+R.length+D.length) (T.length+P.length+A.length) l n p (by omega)
    apply z (T ++ Q ++ B ++ X) (T ++ R ++ D ++ Y) (T ++ P ++ A ++ Z)
    · simpa only [List.length_append] using xx
    · simpa only [List.length_append] using yy
    · simpa only [List.length_append] using zz
    simp only [eq,List.mem_append]
    grind
  · intro l a q la lq all
    let j := m-(T.length+P.length+A.length)
    let i := m-Q.length
    apply z (Q ++ R ++ T ++ D ++ U.drop j ++ B.drop i)
      (T ++ P ++ A ++ U.take j) (Q ++ B.take i)
    · simp only [List.length_append,List.length_drop,i,j]
      omega
    · simp only [List.length_append,List.length_take,j]; omega
    · simp only [List.length_append,List.length_take,i]; omega
    intro x y e
    have su := split_at U j y
    have sb := split_at B i y
    simp only [List.mem_append]
    grind
  · intro h a q tot
    obtain ⟨X,Y,eq,xx,yy⟩ := twoSlots (Q ++ U) m (R.length+T.length+D.length)
      (T.length+P.length+A.length) h a (by rw [List.length_append]; omega)
    apply z (R ++ T ++ D ++ X) (T ++ P ++ A ++ Y) (Q ++ B)
    · simpa only [List.length_append] using xx
    · simpa only [List.length_append] using yy
    · rw [List.length_append]; exact q
    intro x y e
    have s := split_test eq y
    simp only [List.mem_append] at s ⊢
    grind
  · intro p pa l r tot
    let j := m-(T.length+P.length)
    obtain ⟨X,Y,eq,xx,yy⟩ := twoSlots (P ++ U) m
      (T.length+Q.length+B.length+(A.drop j).length)
      (T.length+R.length+D.length+(A.drop j).length)
      (by rw [List.length_drop]; unfold j; omega)
      (by rw [List.length_drop]; unfold j; omega)
      (by rw [List.length_append,List.length_drop]; unfold j; omega)
    apply z (T ++ Q ++ B ++ A.drop j ++ X)
      (T ++ R ++ D ++ A.drop j ++ Y) (T ++ P ++ A.take j)
    · simpa only [List.length_append] using xx
    · simpa only [List.length_append] using yy
    · simp only [List.length_append,List.length_take,j]; omega
    intro x y e
    have sx := split_test eq x
    have sy := split_test eq y
    have sa := split_at A j y
    simp only [List.mem_append] at sx sy ⊢
    grind
  · intro h r j all
    obtain ⟨X,Y,eq,xx,yy⟩ := twoSlots A m (T.length+P.length+R.length+D.length)
      (T.length+P.length) r (by omega) (by omega)
    have len : A.length = X.length + Y.length := by rw [eq,List.length_append]
    obtain ⟨F,G,H,em,fl,gl,hl⟩ := threeSlots U m (T.length+Q.length+B.length)
      (T.length+P.length+R.length+D.length+X.length)
      (T.length+P.length+Y.length) h xx yy (by omega)
    apply z (T ++ Q ++ B ++ F) (T ++ P ++ R ++ D ++ X ++ G) (T ++ P ++ Y ++ H)
    · simpa only [List.length_append] using fl
    · simpa only [List.length_append] using gl
    · simpa only [List.length_append] using hl
    simp only [eq,em,List.mem_append]
    grind
  · intro h q j all
    obtain ⟨X,Y,eq,xx,yy⟩ := twoSlots A m (T.length+P.length+Q.length+B.length)
      (T.length+P.length) q (by omega) (by omega)
    have len : A.length = X.length + Y.length := by rw [eq,List.length_append]
    obtain ⟨F,G,H,em,fl,gl,hl⟩ := threeSlots U m (T.length+R.length+D.length)
      (T.length+P.length+Q.length+B.length+X.length)
      (T.length+P.length+Y.length) h xx yy (by omega)
    apply z (T ++ R ++ D ++ F) (T ++ P ++ Q ++ B ++ X ++ G) (T ++ P ++ Y ++ H)
    · simpa only [List.length_append] using fl
    · simpa only [List.length_append] using gl
    · simpa only [List.length_append] using hl
    simp only [eq,em,List.mem_append]
    grind
  · intro d h j all
    have ed := List.eq_nil_of_length_eq_zero d
    obtain ⟨X,Y,eq,xx,yy⟩ := twoSlots A m (T.length+P.length)
      (T.length+P.length) (by omega) (by omega) (by omega)
    have len : A.length = X.length + Y.length := by rw [eq,List.length_append]
    obtain ⟨F,G,H,em,fl,gl,hl⟩ := threeSlots (R ++ U) m (T.length+Q.length+B.length)
      (T.length+P.length+X.length) (T.length+P.length+Y.length) h xx yy
      (by rw [List.length_append]; omega)
    apply z (T ++ Q ++ B ++ F) (T ++ P ++ X ++ G) (T ++ P ++ Y ++ H)
    · simpa only [List.length_append] using fl
    · simpa only [List.length_append] using gl
    · simpa only [List.length_append] using hl
    intro x y e
    have s := split_test em y
    simp only [eq,ed,List.not_mem_nil,List.mem_append] at s e ⊢
    grind

end Seven
