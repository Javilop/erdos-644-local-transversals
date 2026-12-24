import Tables
import Bound

/-! Erdős problem 644, the upper bound for nine local edges.
Sets are predicates. A set has at most t elements when it has a repetition-free
enumeration of length at most t. Neither the ground set nor the family of
edges is required to be finite. -/
namespace Nine

variable {α : Type} {k : Nat}

theorem spectrum9 [DecidableEq α] {H : List α → Prop}
    (U : Uniform H k) (loc : Local9 H) (av : Avoid H (budget k)) :
    LocalPairs.Spectrum (46*k) (33*k) (LocalPairs.bad9 k) (pairSizes H) :=
  spectrum_of_six U loc av (six_bins α k)

theorem bound9 {H : List α → Prop} (U : Uniform H k) (loc : Local9 H) :
    Cover H (33*k/46 + 2) := by
  classical
  exact bound_of_six U loc (six_bins α k)

def AtMost (E : α → Prop) (t : Nat) : Prop :=
  ∃ S : List α, S.Nodup ∧ S.length ≤ t ∧ ∀ x, E x ↔ x ∈ S

def Cardinality (E : α → Prop) (k : Nat) : Prop :=
  ∃ S : List α, S.Nodup ∧ S.length = k ∧ ∀ x, E x ↔ x ∈ S

def Transversal (H : (α → Prop) → Prop) (T : α → Prop) : Prop :=
  ∀ E, H E → ∃ x, T x ∧ E x

def Property9 (H : (α → Prop) → Prop) : Prop :=
  ∀ F : (α → Prop) → Prop, (∀ E, F E → H E) → AtMost F 9 →
    ∃ T : α → Prop, AtMost T 2 ∧ Transversal F T

private def support (S : List α) := fun x => x ∈ S

private def enc (H : (α → Prop) → Prop) (k : Nat) (A : List α) : Prop :=
  A.Nodup ∧ A.length = k ∧ H (support A)

private theorem local_of_property (H : (α → Prop) → Prop) (loc : Property9 H) :
    Local9 (enc H k) := by
  classical
  intro E ne nine edges
  obtain ⟨L,nl,ll,ml⟩ := clean (E.map support)
  have short : L.length ≤ 9 := by rw [List.length_map] at ll; omega
  have sub : ∀ A, support L A → H A := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp ((ml _).mp ha)
    exact (edges B hb).2.2
  obtain ⟨T,⟨S,_,two,ms⟩,hit⟩ := loc (support L) sub ⟨L,nl,short,fun _ => Iff.rfl⟩
  have meets (A) (ha : A ∈ E) : ∃ x, x ∈ S ∧ x ∈ A := by
    have mem : support A ∈ L := (ml _).mpr (List.mem_map.mpr ⟨A,ha,rfl⟩)
    obtain ⟨x,hx,a⟩ := hit _ mem
    exact ⟨x,(ms x).mp hx,a⟩
  cases S with
  | nil =>
    cases E with
    | nil => exact False.elim (ne rfl)
    | cons A E =>
      obtain ⟨_,bad,_⟩ := meets A (by simp)
      exact False.elim (List.not_mem_nil bad)
  | cons x S =>
    cases S with
    | nil =>
      refine ⟨x,x,?_⟩
      intro A ha
      obtain ⟨u,hu,a⟩ := meets A ha
      simp only [List.mem_singleton] at hu
      exact .inl (hu ▸ a)
    | cons y S =>
      have empty : S = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_cons] at two
        omega
      subst S
      refine ⟨x,y,?_⟩
      intro A ha
      obtain ⟨u,hu,a⟩ := meets A ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · exact .inl a
      · exact .inr a

/-- The nine-edge theorem in terms of actual sets and subfamilies. -/
theorem erdos644_r9 (H : (α → Prop) → Prop) (U : ∀ E, H E → Cardinality E k)
    (loc : Property9 H) :
    ∃ T : α → Prop, AtMost T (33*k/46 + 2) ∧ Transversal H T := by
  have u : Uniform (enc H k) k := fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨S,ns,ls,hit⟩ := bound9 u (local_of_property H loc)
  refine ⟨support S,⟨S,ns,ls,fun _ => Iff.rfl⟩,?_⟩
  intro E he
  obtain ⟨A,na,la,ma⟩ := U E he
  have eq : E = support A := funext (fun x => propext (ma x))
  obtain ⟨x,hx,a⟩ := hit A ⟨na,la,eq ▸ he⟩
  exact ⟨x,hx,(ma x).mpr a⟩

end Nine
