import SevenFinal
import Eight
import Ten

/-! Common predicate-level interface. Cardinalities are witnessed by
repetition-free finite enumerations. No finiteness assumption on H is needed. -/
namespace LocalCover
open Nine
variable {α : Type} {k : Nat}

private theorem zero {r b : Nat} (hr : 0 < r) {F : List α → Prop}
    (unif : Uniform F 0) (loc : Local r F) : Cover F b := by
  refine ⟨[],by simp,by simp,?_⟩
  intro E he
  have empty : E = [] := List.eq_nil_of_length_eq_zero (unif _ he).2
  obtain ⟨x,y,hits⟩ := loc [E] (by simp) (by simp; omega) (by simp [he])
  have pair := hits E (by simp)
  simp [PairHits,empty] at pair

theorem r7 (H : (α → Prop) → Prop)
    (uniform : ∀ E, H E → Cardinality E k) (local7 : Property 7 H) :
    ∃ T : α → Prop, AtMost T ((73*k+86)/87+1) ∧ Transversal H T := by
  by_cases hk : 0 < k
  · exact Seven.erdos644_r7 hk H uniform local7
  have eq : k = 0 := by omega
  subst k
  exact to_sets (zero (by decide : 0 < 7)) H uniform local7

theorem r8 (H : (α → Prop) → Prop)
    (uniform : ∀ E, H E → Cardinality E k) (local8 : Property 8 H) :
    ∃ T : α → Prop, AtMost T (34*k/43+2) ∧ Transversal H T :=
  Eight.erdos644_r8 H uniform local8

theorem r9 (H : (α → Prop) → Prop)
    (uniform : ∀ E, H E → Cardinality E k) (local9 : Property 9 H) :
    ∃ T : α → Prop, AtMost T (33*k/46+2) ∧ Transversal H T :=
  Nine.erdos644_r9 H uniform local9

theorem r10 (H : (α → Prop) → Prop)
    (uniform : ∀ E, H E → Cardinality E k) (local10 : Property 10 H) :
    ∃ T : α → Prop, AtMost T (101*k/150+2) ∧ Transversal H T := by
  by_cases hk : 0 < k
  · exact Ten.erdos644_r10 hk H uniform local10
  have eq : k = 0 := by omega
  subst k
  exact to_sets (zero (by decide : 0 < 10)) H uniform local10

end LocalCover
