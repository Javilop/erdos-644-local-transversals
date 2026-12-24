import Extended
import Audit9
open Nine LocalCover LocalPairs

example : ∀ {α : Type} {k : Nat} (H : (α → Prop) → Prop),
    (∀ E, H E → ∃ A : List α, A.Nodup ∧ A.length = k ∧ ∀ x, E x ↔ x ∈ A) →
    (∀ F : (α → Prop) → Prop, (∀ E, F E → H E) →
      (∃ L : List (α → Prop), L.Nodup ∧ L.length ≤ 7 ∧ ∀ E, F E ↔ E ∈ L) →
      ∃ T : α → Prop, (∃ P : List α, P.Nodup ∧ P.length ≤ 2 ∧ ∀ x, T x ↔ x ∈ P) ∧
        ∀ E, F E → ∃ x, T x ∧ E x) →
    ∃ T : α → Prop,
      (∃ S : List α, S.Nodup ∧ S.length ≤ (73*k+86)/87 + 1 ∧ ∀ x, T x ↔ x ∈ S) ∧
        ∀ E, H E → ∃ x, T x ∧ E x :=
  @LocalCover.r7

example : ∀ {α : Type} {k : Nat} (H : (α → Prop) → Prop),
    (∀ E, H E → ∃ A : List α, A.Nodup ∧ A.length = k ∧ ∀ x, E x ↔ x ∈ A) →
    (∀ F : (α → Prop) → Prop, (∀ E, F E → H E) →
      (∃ L : List (α → Prop), L.Nodup ∧ L.length ≤ 8 ∧ ∀ E, F E ↔ E ∈ L) →
      ∃ T : α → Prop, (∃ P : List α, P.Nodup ∧ P.length ≤ 2 ∧ ∀ x, T x ↔ x ∈ P) ∧
        ∀ E, F E → ∃ x, T x ∧ E x) →
    ∃ T : α → Prop,
      (∃ S : List α, S.Nodup ∧ S.length ≤ 34*k/43 + 2 ∧ ∀ x, T x ↔ x ∈ S) ∧
        ∀ E, H E → ∃ x, T x ∧ E x :=
  @LocalCover.r8

example : ∀ {α : Type} {k : Nat} (H : (α → Prop) → Prop),
    (∀ E, H E → ∃ A : List α, A.Nodup ∧ A.length = k ∧ ∀ x, E x ↔ x ∈ A) →
    (∀ F : (α → Prop) → Prop, (∀ E, F E → H E) →
      (∃ L : List (α → Prop), L.Nodup ∧ L.length ≤ 9 ∧ ∀ E, F E ↔ E ∈ L) →
      ∃ T : α → Prop, (∃ P : List α, P.Nodup ∧ P.length ≤ 2 ∧ ∀ x, T x ↔ x ∈ P) ∧
        ∀ E, F E → ∃ x, T x ∧ E x) →
    ∃ T : α → Prop,
      (∃ S : List α, S.Nodup ∧ S.length ≤ 33*k/46 + 2 ∧ ∀ x, T x ↔ x ∈ S) ∧
        ∀ E, H E → ∃ x, T x ∧ E x :=
  @LocalCover.r9

example : ∀ {α : Type} {k : Nat} (H : (α → Prop) → Prop),
    (∀ E, H E → ∃ A : List α, A.Nodup ∧ A.length = k ∧ ∀ x, E x ↔ x ∈ A) →
    (∀ F : (α → Prop) → Prop, (∀ E, F E → H E) →
      (∃ L : List (α → Prop), L.Nodup ∧ L.length ≤ 10 ∧ ∀ E, F E ↔ E ∈ L) →
      ∃ T : α → Prop, (∃ P : List α, P.Nodup ∧ P.length ≤ 2 ∧ ∀ x, T x ↔ x ∈ P) ∧
        ∀ E, F E → ∃ x, T x ∧ E x) →
    ∃ T : α → Prop,
      (∃ S : List α, S.Nodup ∧ S.length ≤ 101*k/150 + 2 ∧ ∀ x, T x ↔ x ∈ S) ∧
        ∀ E, H E → ∃ x, T x ∧ E x :=
  @LocalCover.r10

#print axioms LocalCover.r7
#print axioms LocalCover.r8
#print axioms LocalCover.r9
#print axioms LocalCover.r10
#print axioms Seven.pooled
#print axioms Seven.star
#print axioms Seven.rules
#print axioms Seven.box
#print axioms Seven.bounded
#print axioms Seven.middle
#print axioms Seven.chosen
#print axioms Seven.gap
#print axioms Seven.starts
#print axioms Seven.second
#print axioms Seven.strong1
#print axioms Seven.strong2
#print axioms Seven.strong3
#print axioms Seven.data
#print axioms Seven.orient
#print axioms Seven.charge
#print axioms Seven.pivot
#print axioms Seven.comparison
#print axioms Seven.tighten
#print axioms Seven.prepare
#print axioms Seven.arithmetic
#print axioms Seven.select
#print axioms Seven.supply
#print axioms Seven.adjust
#print axioms Seven.colour_bins
#print axioms Seven.colour
#print axioms Seven.final_counts
#print axioms Seven.close
#print axioms Seven.bound7
#print axioms Seven.erdos644_r7
#print axioms Eight.spectrum
#print axioms Eight.select
#print axioms Eight.final_bins
#print axioms Eight.tables
#print axioms Eight.amountsI
#print axioms Eight.amountsII
#print axioms Eight.erdos644_r8
#print axioms Ten.spectrum
#print axioms Ten.four
#print axioms Ten.final_bins
#print axioms Ten.tables
#print axioms Ten.amountsI
#print axioms Ten.amountsII
#print axioms Ten.amountsIII
#print axioms Ten.erdos644_r10
