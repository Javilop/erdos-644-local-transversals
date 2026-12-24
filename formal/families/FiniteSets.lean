/- Finite sets represented by lists without repetitions. The underlying type
   and the family of edges may both be infinite. -/
namespace Nine

variable {α : Type} [DecidableEq α]

def both (A B : List α) := A.filter (fun x => decide (x ∈ B))
def diff (A B : List α) := A.filter (fun x => decide (x ∉ B))
def ov (A B : List α) := (both A B).length

def Apart (A B : List α) : Prop := ∀ x, x ∈ A → x ∈ B → False
def Empty3 (A B C : List α) : Prop := ∀ x, x ∈ A → x ∈ B → x ∈ C → False

def Uniform (H : List α → Prop) (k : Nat) : Prop :=
  ∀ A, H A → A.Nodup ∧ A.length = k

def Hits (H : List α → Prop) (S : List α) : Prop :=
  ∀ A, H A → ∃ x, x ∈ S ∧ x ∈ A

def Cover (H : List α → Prop) (t : Nat) : Prop :=
  ∃ S : List α, S.Nodup ∧ S.length ≤ t ∧ Hits H S

def Avoid (H : List α → Prop) (t : Nat) : Prop :=
  ∀ S : List α, S.length ≤ t → ∃ A, H A ∧ Apart S A

def PairHits (x y : α) (A : List α) : Prop := x ∈ A ∨ y ∈ A

/-- Two points may coincide. Empty subfamilies need no points. -/
def Local9 (H : List α → Prop) : Prop :=
  ∀ E : List (List α), E ≠ [] → E.length ≤ 9 → (∀ A, A ∈ E → H A) →
    ∃ x y : α, ∀ A, A ∈ E → PairHits x y A

theorem clean (S : List α) :
    ∃ T : List α, T.Nodup ∧ T.length ≤ S.length ∧ ∀ x, x ∈ T ↔ x ∈ S := by
  induction S with
  | nil => exact ⟨[], by simp⟩
  | cons a S ih =>
    obtain ⟨T, ht, hl, hm⟩ := ih
    by_cases h : a ∈ T
    · refine ⟨T, ht, by simp; omega, ?_⟩
      intro x
      simp only [List.mem_cons]
      exact ⟨fun hx => Or.inr ((hm x).mp hx), by
        rintro (rfl | hx)
        · exact h
        · exact (hm x).mpr hx⟩
    · exact ⟨a :: T, List.nodup_cons.mpr ⟨h, ht⟩, by simpa using hl, by simp [hm]⟩

theorem cover_of_hits {H : List α → Prop} {S : List α} {t : Nat}
    (hs : S.length ≤ t) (h : Hits H S) : Cover H t := by
  obtain ⟨T, ht, hl, hm⟩ := clean S
  refine ⟨T, ht, Nat.le_trans hl hs, ?_⟩
  intro A hA
  obtain ⟨x, hx, ha⟩ := h A hA
  exact ⟨x, (hm x).mpr hx, ha⟩

theorem avoid_of_no_cover {H : List α → Prop} {t : Nat} (h : ¬ Cover H t) :
    Avoid H t := by
  intro S hs
  apply Classical.byContradiction
  intro fail
  apply h
  apply cover_of_hits hs
  intro A ha
  apply Classical.byContradiction
  intro miss
  exact fail ⟨A, ha, fun x hx hxA => miss ⟨x, hx, hxA⟩⟩

omit [DecidableEq α] in
theorem avoid_nonempty {H : List α → Prop} {t : Nat} (h : Avoid H t) : ∃ A, H A := by
  obtain ⟨A, ha, _⟩ := h [] (Nat.zero_le _)
  exact ⟨A, ha⟩

omit [DecidableEq α] in
theorem apart_symm {A B : List α} (h : Apart A B) : Apart B A :=
  fun x hb ha => h x ha hb

@[simp] theorem mem_both {A B : List α} {x : α} : x ∈ both A B ↔ x ∈ A ∧ x ∈ B := by
  simp [both]

@[simp] theorem mem_diff {A B : List α} {x : α} : x ∈ diff A B ↔ x ∈ A ∧ x ∉ B := by
  simp [diff]

theorem clean_both {A : List α} (h : A.Nodup) (B : List α) : (both A B).Nodup :=
  h.sublist List.filter_sublist

theorem clean_diff {A : List α} (h : A.Nodup) (B : List α) : (diff A B).Nodup :=
  h.sublist List.filter_sublist

theorem partition (A B : List α) : ov A B + (diff A B).length = A.length := by
  unfold ov both diff
  induction A with
  | nil => simp
  | cons x A ih =>
    by_cases hx : x ∈ B <;> simp [hx] at * <;> omega

theorem ov_le (A B : List α) : ov A B ≤ A.length := List.length_filter_le _ _

theorem ov_comm {A B : List α} (ha : A.Nodup) (hb : B.Nodup) : ov A B = ov B A := by
  apply Nat.le_antisymm
  · exact (clean_both ha B).length_le_of_subset fun _ hx =>
      mem_both.mpr (mem_both.mp hx).symm
  · exact (clean_both hb A).length_le_of_subset fun _ hx =>
      mem_both.mpr (mem_both.mp hx).symm

theorem ov_self (A : List α) : ov A A = A.length := by
  have : both A A = A := List.filter_eq_self.mpr fun x hx => by simpa using hx
  rw [ov, this]

theorem two_in_one {A B C : List α} (ha : A.Nodup) (h : Empty3 A B C) :
    ov A B + ov A C ≤ A.length := by
  have sub : both A C ⊆ diff A B := by
    intro x hx
    obtain ⟨hxA, hxC⟩ := mem_both.mp hx
    exact mem_diff.mpr ⟨hxA, fun hxB => h x hxA hxB hxC⟩
  have le : ov A C ≤ (diff A B).length := (clean_both ha C).length_le_of_subset sub
  have := partition A B
  omega

theorem ov_bound_of_apart {A D S : List α} (hs : S.Nodup)
    (sub : S ⊆ A) (miss : Apart S D) : ov A D + S.length ≤ A.length := by
  have h : S ⊆ diff A D := fun x hx => mem_diff.mpr ⟨sub hx, miss x hx⟩
  have le := hs.length_le_of_subset h
  have := partition A D
  omega

omit [DecidableEq α] in
theorem clean_take {S : List α} (h : S.Nodup) (t : Nat) : (S.take t).Nodup := by
  have he : (S.take t ++ S.drop t).Nodup := by rw [List.take_append_drop]; exact h
  exact (List.nodup_append.mp he).1

theorem ov_after_take {A B D : List α} {t : Nat} (ha : A.Nodup)
    (h : Apart (both A B ++ (diff A B).take t) D) :
    ov A D ≤ A.length - ov A B - t := by
  have sub : both A D ⊆ (diff A B).drop t := by
    intro x hx
    obtain ⟨hxA, hxD⟩ := mem_both.mp hx
    have nd : x ∈ diff A B := mem_diff.mpr ⟨hxA, fun hb =>
      h x (List.mem_append.mpr (Or.inl (mem_both.mpr ⟨hxA, hb⟩))) hxD⟩
    rw [← List.take_append_drop t (diff A B)] at nd
    exact (List.mem_append.mp nd).resolve_left fun ht =>
      h x (List.mem_append.mpr (Or.inr ht)) hxD
  have cap : ov A D ≤ ((diff A B).drop t).length := (clean_both ha D).length_le_of_subset sub
  rw [List.length_drop] at cap
  have := partition A B
  omega

end Nine
