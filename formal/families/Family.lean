import Nine

/-! Common interface for arbitrary local family size. -/
namespace LocalCover
open Nine
variable {α : Type} {k r t : Nat} {H : List α → Prop}

def Local (r : Nat) (H : List α → Prop) : Prop :=
  ∀ E : List (List α), E ≠ [] → E.length ≤ r → (∀ A, A ∈ E → H A) →
    ∃ x y : α, ∀ A, A ∈ E → PairHits x y A

theorem no_bin_cover (loc : Local r H) (av : Avoid H t)
    (E bins : List (List α)) (ne : E ≠ []) (count : E.length + bins.length ≤ r)
    (edges : ∀ A, A ∈ E → H A) (small : ∀ S, S ∈ bins → S.length ≤ t)
    (traps : Traps E bins) : False := by
  obtain ⟨D,len,hd,each⟩ := avoid_each av bins small
  have allH : ∀ A, A ∈ E ++ D → H A :=
    fun A ha => (List.mem_append.mp ha).elim (edges A) (hd A)
  obtain ⟨x,y,hits⟩ := loc (E ++ D) (by simp [ne]) (by simpa [len] using count) allH
  obtain ⟨S,hs,hx,hy⟩ := traps x y (fun A ha => hits A (List.mem_append.mpr (.inl ha)))
  obtain ⟨A,ha,miss⟩ := each S hs
  exact (hits A (List.mem_append.mpr (.inr ha))).elim (miss x hx) (miss y hy)

def Property (r : Nat) (H : (α → Prop) → Prop) : Prop :=
  ∀ F : (α → Prop) → Prop, (∀ E, F E → H E) → AtMost F r →
    ∃ T : α → Prop, AtMost T 2 ∧ Transversal F T

private def support (S : List α) := fun x => x ∈ S

private def enc (H : (α → Prop) → Prop) (k : Nat) (A : List α) : Prop :=
  A.Nodup ∧ A.length = k ∧ H (support A)

private theorem local_of_property (H : (α → Prop) → Prop) (loc : Property r H) :
    Local r (enc H k) := by
  classical
  intro E ne nine edges
  obtain ⟨L,nl,ll,ml⟩ := clean (E.map support)
  have short : L.length ≤ r := by rw [List.length_map] at ll; omega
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

/-- Convert a list-level bound to arbitrary set families. -/
theorem to_sets {b : Nat}
    (bound : ∀ {F : List α → Prop}, Uniform F k → Local r F → Cover F b) (H : (α → Prop) → Prop) (U : ∀ E, H E → Cardinality E k)
    (loc : Property r H) :
    ∃ T : α → Prop, AtMost T b ∧ Transversal H T := by
  have u : Uniform (enc H k) k := fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨S,ns,ls,hit⟩ := bound u (local_of_property H loc)
  refine ⟨support S,⟨S,ns,ls,fun _ => Iff.rfl⟩,?_⟩
  intro E he
  obtain ⟨A,na,la,ma⟩ := U E he
  have eq : E = support A := funext (fun x => propext (ma x))
  obtain ⟨x,hx,a⟩ := hit A ⟨na,la,eq ▸ he⟩
  exact ⟨x,hx,(ma x).mpr a⟩

end LocalCover
