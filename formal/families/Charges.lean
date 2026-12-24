import Four

/-! A counting proof of the required Hall inequalities. Charge each vertex
once for every ordered pair of edges containing it and missing it, respectively.
This gives at least three charges, all directed to eligible bins. -/
namespace Nine
open Bin Classical

variable {α : Type}

noncomputable def charge (B : Bin → List α) (V : List α) (i : Bin) : Nat :=
  cnt V (fun x => x ∈ B b0 ∧ x ∉ B i) + cnt V (fun x => x ∈ B b1 ∧ x ∉ B i) +
  cnt V (fun x => x ∈ B b2 ∧ x ∉ B i) + cnt V (fun x => x ∈ B b3 ∧ x ∉ B i)

theorem part_mono {p q : Prop} {a b : Nat} (h : p → q) (e : a ≤ b) :
    part p a ≤ part q b := by
  by_cases hp : p
  · simpa [part,hp,h hp] using e
  · simp [part,hp]

theorem total_mono {s t : Mask} {a b : Bin → Nat} (h : ∀ i, s i → t i)
    (e : ∀ i, a i ≤ b i) : total a s ≤ total b t := by
  have item (i : Bin) := part_mono (h i) (e i)
  have h0 := item b0
  have h1 := item b1
  have h2 := item b2
  have h3 := item b3
  unfold total
  omega

theorem charge_cons (B : Bin → List α) (x : α) (V : List α) (s : Mask) :
    total (charge B (x::V)) s = total (charge B V) s + total (charge B [x]) s := by
  have item (i : Bin) :
      part (s i) (charge B (x::V) i) = part (s i) (charge B V i) + part (s i) (charge B [x] i) := by
    by_cases h : s i
    · simp [part,h,charge,cnt_cons]; omega
    · simp [part,h]
  have h0 := item b0
  have h1 := item b1
  have h2 := item b2
  have h3 := item b3
  unfold total
  omega

theorem charge_one (B : Bin → List α) (x : α) (present : ∃ i, x ∈ B i)
    (absent : ∃ i, x ∉ B i) : 3 ≤ total (charge B [x]) (fun i => x ∉ B i) := by
  have yes : x ∈ B b0 ∨ x ∈ B b1 ∨ x ∈ B b2 ∨ x ∈ B b3 := by
    obtain ⟨i,h⟩ := present
    cases i <;> simp [h]
  have no : x ∉ B b0 ∨ x ∉ B b1 ∨ x ∉ B b2 ∨ x ∉ B b3 := by
    obtain ⟨i,h⟩ := absent
    cases i <;> simp [h]
  by_cases a : x ∈ B b0 <;> by_cases b : x ∈ B b1 <;>
    by_cases c : x ∈ B b2 <;> by_cases d : x ∈ B b3 <;>
    simp [total,part,charge,cnt_cons,a,b,c,d] at yes no ⊢

theorem charge_lower (B : Bin → List α) (V : List α) (present : ∀ x, x ∈ V → ∃ i, x ∈ B i)
    (absent : ∀ x, ∃ i, x ∉ B i) (s : Mask) :
    3 * cnt V (forced (fun x i => x ∉ B i) s) ≤ total (charge B V) s := by
  induction V with
  | nil => simp
  | cons x V ih =>
    have step := ih (fun y hy => present y (List.mem_cons.mpr (.inr hy)))
    rw [cnt_cons, charge_cons]
    by_cases h : forced (fun x i => x ∉ B i) s x
    · have lo := charge_one B x (present x (by simp)) (absent x)
      have le := total_mono (a:=charge B [x]) (b:=charge B [x])
        (s:=fun i => x ∉ B i) (t:=s) h (fun _ => Nat.le_refl _)
      rw [ite_eq_left h]; omega
    rw [ite_eq_right h]; omega

variable [DecidableEq α]

theorem count_diff_le {V : List α} (nv : V.Nodup) (A B : List α) :
    cnt V (fun x => x ∈ A ∧ x ∉ B) ≤ (diff A B).length := by
  unfold cnt
  apply (nv.sublist List.filter_sublist).length_le_of_subset
  intro x hx
  have h := (List.mem_filter.mp hx).2
  simpa only [mem_diff, decide_eq_true_eq] using h

theorem charge_upper {H : List α → Prop} {k : Nat} (U : Uniform H k)
    (B : Bin → List α) {V : List α} (nv : V.Nodup) (edges : ∀ i, H (B i))
    (near : ∀ i j, Close k (B i) (B j)) (i : Bin) : charge B V i ≤ 3 * spare k := by
  have h (j : Bin) : cnt V (fun x => x ∈ B j ∧ x ∉ B i) ≤ spare k := by
    have le := count_diff_le nv (B j) (B i)
    have eq := partition (B j) (B i)
    have sz := (U _ (edges j)).2
    have gap := near j i
    unfold Close at gap
    unfold spare
    omega
  have diag : cnt V (fun x => x ∈ B i ∧ x ∉ B i) = 0 := by
    have le := count_diff_le nv (B i) (B i)
    have eq := partition (B i) (B i)
    rw [ov_self] at eq
    omega
  have h0 := h b0
  have h1 := h b1
  have h2 := h b2
  have h3 := h b3
  unfold charge
  cases i <;> omega

theorem hall_four {H : List α → Prop} {k : Nat} (U : Uniform H k)
    (B : Bin → List α) {V : List α} (nv : V.Nodup) (edges : ∀ i, H (B i))
    (near : ∀ i j, Close k (B i) (B j))
    (present : ∀ x, x ∈ V → ∃ i, x ∈ B i) (absent : ∀ x, ∃ i, x ∉ B i) :
    Hall (fun x i => x ∉ B i) V (fun _ => spare k) := by
  intro s
  have low := charge_lower B V present absent s
  have high := total_mono (s:=s) (t:=s) (b:=fun _ => 3 * spare k)
    (fun _ h => h) (charge_upper U B nv edges near)
  have item (i : Bin) : part (s i) (3 * spare k) = 3 * part (s i) (spare k) := by
    by_cases h : s i <;> simp [part,h]
  have eq : total (fun _ => 3 * spare k) s = 3 * total (fun _ => spare k) s := by
    dsimp only [total]
    rw [item,item,item,item]; omega
  rw [eq] at high
  omega

end Nine
