/-! Integral capacitated matching for four labeled bins.
A vertex is forced into a set of bins if every eligible bin lies in it.
The proof removes one vertex, then uses the union of tight sets. -/
namespace Nine
open Classical

inductive Bin where
  | b0 | b1 | b2 | b3
  deriving DecidableEq
open Bin

variable {α : Type}

noncomputable def cnt (V : List α) (P : α → Prop) : Nat :=
  (V.filter (fun x => decide (P x))).length

@[simp] theorem cnt_nil (P : α → Prop) : cnt [] P = 0 := rfl
theorem cnt_cons (x : α) (V : List α) (P : α → Prop) :
    cnt (x::V) P = cnt V P + (if P x then 1 else 0) := by
  by_cases h : P x <;> simp [cnt,h]

abbrev Mask := Bin → Prop

noncomputable def part (p : Prop) (n : Nat) := if p then n else 0

noncomputable def total (c : Bin → Nat) (m : Mask) : Nat :=
  part (m b0) (c b0) + part (m b1) (c b1) +
  part (m b2) (c b2) + part (m b3) (c b3)

def forced (E : α → Bin → Prop) (s : Mask) (x : α) := ∀ i, E x i → s i

def Hall (E : α → Bin → Prop) (V : List α) (c : Bin → Nat) :=
  ∀ s, cnt V (forced E s) ≤ total c s

def tight (E : α → Bin → Prop) (V : List α) (c : Bin → Nat) (s : Mask) :=
  cnt V (forced E s) = total c s

theorem modular (c : Bin → Nat) (s t : Mask) :
    total c s + total c t =
      total c (fun i => s i ∨ t i) + total c (fun i => s i ∧ t i) := by
  have item (i : Bin) : part (s i) (c i) + part (t i) (c i) =
      part (s i ∨ t i) (c i) + part (s i ∧ t i) (c i) := by
    by_cases h : s i <;> by_cases q : t i <;> simp [part,h,q]
  have h0 := item b0
  have h1 := item b1
  have h2 := item b2
  have h3 := item b3
  dsimp only [total]
  omega

theorem supermodular (E : α → Bin → Prop) (V : List α) (s t : Mask) :
    cnt V (forced E s) + cnt V (forced E t) ≤
      cnt V (forced E (fun i => s i ∨ t i)) + cnt V (forced E (fun i => s i ∧ t i)) := by
  induction V with
  | nil => simp
  | cons x V ih =>
    simp only [cnt_cons]
    by_cases hs : forced E s x
    · have h : forced E (fun i => s i ∨ t i) x := fun i hi => .inl (hs i hi)
      by_cases ht : forced E t x
      · have q : forced E (fun i => s i ∧ t i) x := fun i hi => ⟨hs i hi,ht i hi⟩
        rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left h, ite_eq_left q]; omega
      rw [ite_eq_left hs, ite_eq_right ht, ite_eq_left h]; omega
    by_cases ht : forced E t x
    · have h : forced E (fun i => s i ∨ t i) x := fun i hi => .inr (ht i hi)
      rw [ite_eq_right hs, ite_eq_left ht, ite_eq_left h]; omega
    rw [ite_eq_right hs, ite_eq_right ht]; omega

variable {E : α → Bin → Prop} {V : List α} {c : Bin → Nat}

theorem tight_union (h : Hall E V c) {s t : Mask}
    (hs : tight E V c s) (ht : tight E V c t) :
    tight E V c (fun i => s i ∨ t i) := by
  have one := h (fun i => s i ∨ t i)
  have two := h (fun i => s i ∧ t i)
  have three := modular c s t
  have four := supermodular E V s t
  unfold tight at *
  omega

theorem hall_step {x : α} (hall : Hall E (x::V) c) :
    ∃ i, E x i ∧ 0 < c i ∧ Hall E V (fun j => if j = i then c j - 1 else c j) := by
  have tail : Hall E V c := by
    intro s
    have := hall s
    rw [cnt_cons] at this
    omega
  have choose : ∃ i, E x i ∧ ∀ s, s i → ¬tight E V c s := by
    apply Classical.byContradiction
    intro no
    have blocked (i : Bin) : ∃ s, tight E V c s ∧ (E x i → s i) := by
      by_cases e : E x i
      · apply Classical.byContradiction
        intro no_mask
        exact no ⟨i,e,fun s hi t => no_mask ⟨s,t,fun _ => hi⟩⟩
      have empty := tail (fun _ => False)
      refine ⟨fun _ => False, ?_, e⟩
      unfold tight
      simp only [total, part, ite_false] at *
      omega
    obtain ⟨s0,t0,e0⟩ := blocked b0
    obtain ⟨s1,t1,e1⟩ := blocked b1
    obtain ⟨s2,t2,e2⟩ := blocked b2
    obtain ⟨s3,t3,e3⟩ := blocked b3
    let s : Mask := fun i => (s0 i ∨ s1 i) ∨ (s2 i ∨ s3 i)
    have t : tight E V c s :=
      tight_union tail (tight_union tail t0 t1) (tight_union tail t2 t3)
    have all : forced E s x := by
      intro i hi
      cases i with
      | b0 => exact .inl (.inl (e0 hi))
      | b1 => exact .inl (.inr (e1 hi))
      | b2 => exact .inr (.inl (e2 hi))
      | b3 => exact .inr (.inr (e3 hi))
    have lhs := hall s
    rw [cnt_cons, ite_eq_left all] at lhs
    unfold tight at t
    omega
  obtain ⟨i,e,free⟩ := choose
  refine ⟨i,e,?_,?_⟩
  · have a := tail (fun j => j = i)
    have b := free (fun j => j = i) rfl
    unfold tight at b
    have eq : total c (fun j => j = i) = c i := by cases i <;> simp [total,part]
    omega
  · intro s
    have lo := tail s
    by_cases h : s i
    · have ne := free s h
      unfold tight at ne
      have dec : total c s ≤
          total (fun j => if j = i then c j - 1 else c j) s + 1 := by
        cases i <;> simp [total,part,h] <;> omega
      omega
    · have eq : total c s = total (fun j => if j = i then c j - 1 else c j) s := by
        cases i <;> simp [total,part,h]
      exact eq ▸ lo

theorem assign (hall : Hall E V c) :
    ∃ T : Bin → List α, (∀ i, (T i).length ≤ c i) ∧
      ∀ x, x ∈ V → ∃ i, x ∈ T i ∧ E x i := by
  induction V generalizing c with
  | nil => exact ⟨fun _ => [], by simp⟩
  | cons x V ih =>
    obtain ⟨i,e,pos,h⟩ := hall_step hall
    obtain ⟨T,cap,mem⟩ := ih h
    refine ⟨fun j => if j = i then x :: T j else T j, ?_, ?_⟩
    · intro j
      have limit := cap j
      by_cases eq : j = i
      · subst j
        simp at limit ⊢
        omega
      simpa [eq] using limit
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨i, by simp, e⟩
      obtain ⟨j,hj,ej⟩ := mem y hy
      exact ⟨j, by by_cases eq : j = i <;> simp [eq] at hj ⊢ <;> simp [hj], ej⟩

end Nine
