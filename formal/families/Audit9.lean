import Nine
open Nine LocalPairs

/- The first contract deliberately expands every domain-specific predicate.
No local definition hides an additional condition on H or its subfamilies. -/
example : ∀ {α : Type} {k : Nat} (H : (α → Prop) → Prop),
    (∀ E, H E → ∃ A : List α, A.Nodup ∧ A.length = k ∧ ∀ x, E x ↔ x ∈ A) →
    (∀ F : (α → Prop) → Prop, (∀ E, F E → H E) →
      (∃ L : List (α → Prop), L.Nodup ∧ L.length ≤ 9 ∧ ∀ E, F E ↔ E ∈ L) →
      ∃ T : α → Prop, (∃ P : List α, P.Nodup ∧ P.length ≤ 2 ∧ ∀ x, T x ↔ x ∈ P) ∧
        ∀ E, F E → ∃ x, T x ∧ E x) →
    ∃ T : α → Prop,
      (∃ S : List α, S.Nodup ∧ S.length ≤ 33*k/46 + 2 ∧ ∀ x, T x ↔ x ∈ S) ∧
        ∀ E, H E → ∃ x, T x ∧ E x :=
  @Nine.erdos644_r9

example : ∀ {α : Type} {k : Nat} {H : List α → Prop},
    Uniform H k → Local9 H → Cover H (33*k/46 + 2) :=
  @Nine.bound9

example : ∀ {α : Type} {k : Nat} [DecidableEq α] {H : List α → Prop},
    Uniform H k → Local9 H → Avoid H (33*k/46 + 2) →
    Spectrum (46*k) (33*k)
      (fun _ y z => (y ≤ 13*k ∧ z ≤ 24*k) ∨ (13*k ≤ y ∧ z ≤ 23*k ∧ 3*y+2*z ≤ 100*k))
      (fun p => ∃ A B, H A ∧ H B ∧ p = 46 * ov A B) :=
  @Nine.spectrum9

example : ∀ {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat},
    Uniform H k → Avoid H (budget k) → Profiles9 H k →
    Spectrum (46*k) (33*k) (bad9 k) (pairSizes H) :=
  @Nine.buildSpectrum

example : ∀ (α : Type) [DecidableEq α] (k : Nat) (A B D : List α),
    A.Nodup → B.Nodup → D.Nodup → A.length = k → B.length = k → D.length = k →
    Empty3 A B D → ∀ x y z,
    Sorts (46*ov A B) (46*ov A D) (46*ov B D) x y z → bad9 k x y z →
    ∃ bins : List (List α), bins.length ≤ 6 ∧
      (∀ S, S ∈ bins → S.length ≤ 33*k/46 + 2) ∧ Traps [A,B,D] bins :=
  @Nine.six_bins

example : ∀ {α : Type} {H : List α → Prop} {t : Nat}, Local9 H → Avoid H t →
    ∀ E bins : List (List α), E ≠ [] → E.length + bins.length ≤ 9 →
    (∀ A, A ∈ E → H A) → (∀ S, S ∈ bins → S.length ≤ t) → Traps E bins → False :=
  @Nine.no_bin_cover

example : ∀ {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
    {X Y Z : List α}, Uniform H k → Avoid H (budget k) → Profiles9 H k →
    H X → H Y → H Z → Close k X Y → Close k Y Z → 24*k < 46 * ov X Z :=
  @Nine.close_trans

example : ∀ {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat},
    Uniform H k → Avoid H (budget k) → Profiles9 H k →
    ∃ (A : List α) (B : Bin → List α), H A ∧ (∀ i, H (B i)) ∧
      (∀ i, 46 * ov A (B i) < 11*k) ∧ (∀ i j, Close k (B i) (B j)) ∧
      ∀ x, ∃ i, x ∉ B i :=
  @Nine.four_edges

example : ∀ {α : Type} {E : α → Bin → Prop} {V : List α} {c : Bin → Nat},
    (∀ s, cnt V (forced E s) ≤ total c s) →
    ∃ T : Bin → List α, (∀ i, (T i).length ≤ c i) ∧
      ∀ x, x ∈ V → ∃ i, x ∈ T i ∧ E x i :=
  @Nine.assign

example : ∀ {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}, Uniform H k →
    ∀ (B : Bin → List α) {V : List α}, V.Nodup → (∀ i, H (B i)) →
      (∀ i j, Close k (B i) (B j)) → (∀ x, x ∈ V → ∃ i, x ∈ B i) →
      (∀ x, ∃ i, x ∉ B i) →
      Hall (fun x i => x ∉ B i) V (fun _ => (22*k+45)/46) :=
  @Nine.hall_four

#print axioms Nine.erdos644_r9
#print axioms Nine.bound9
#print axioms Nine.spectrum9
#print axioms Nine.buildSpectrum
#print axioms Nine.six_bins
#print axioms Nine.no_bin_cover
#print axioms Nine.close_trans
#print axioms Nine.four_edges
#print axioms Nine.assign
#print axioms Nine.hall_four
#print axioms Nine.weightsI
#print axioms Nine.weightsIIa
#print axioms Nine.weightsIIb
#print axioms Nine.placeI
#print axioms Nine.placeII
#print axioms LocalPairs.gap9
#print axioms LocalPairs.round9
