import BuildSpectrum

namespace Nine
open LocalPairs

variable {α : Type} {H : List α → Prop} {k t : Nat}

/-- Every pair hitting the indicated edges is trapped in one of the bins. -/
def Traps (E bins : List (List α)) : Prop :=
  ∀ x y, (∀ A, A ∈ E → PairHits x y A) → ∃ S, S ∈ bins ∧ x ∈ S ∧ y ∈ S

theorem avoid_each (av : Avoid H t) (bins : List (List α))
    (small : ∀ S, S ∈ bins → S.length ≤ t) :
    ∃ D : List (List α), D.length = bins.length ∧ (∀ A, A ∈ D → H A) ∧
      ∀ S, S ∈ bins → ∃ A, A ∈ D ∧ Apart S A := by
  induction bins with
  | nil => exact ⟨[], by simp⟩
  | cons S bins ih =>
    obtain ⟨A,ha,miss⟩ := av S (small S (by simp))
    obtain ⟨D,len,hd,each⟩ := ih (fun B hb => small B (by simp [hb]))
    refine ⟨A::D, by simp [len], ?_, ?_⟩
    · intro B hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact hd B hb
    · intro T ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨A, by simp, miss⟩
      obtain ⟨B,hb,m⟩ := each T ht
      exact ⟨B, by simp [hb], m⟩

theorem no_bin_cover (loc : Local9 H) (av : Avoid H t)
    (E bins : List (List α)) (ne : E ≠ []) (count : E.length + bins.length ≤ 9)
    (edges : ∀ A, A ∈ E → H A) (small : ∀ S, S ∈ bins → S.length ≤ t)
    (traps : Traps E bins) : False := by
  obtain ⟨D,len,hd,each⟩ := avoid_each av bins small
  have allH : ∀ A, A ∈ E ++ D → H A :=
    fun A ha => (List.mem_append.mp ha).elim (edges A) (hd A)
  obtain ⟨x,y,hits⟩ := loc (E ++ D) (by simp [ne]) (by simpa [len] using count) allH
  obtain ⟨S,hs,hx,hy⟩ := traps x y (fun A ha => hits A (List.mem_append.mpr (.inl ha)))
  obtain ⟨A,ha,miss⟩ := each S hs
  exact (hits A (List.mem_append.mpr (.inr ha))).elim (miss x hx) (miss y hy)

variable [DecidableEq α]

/-- The finite six-bin covering claim, formulated without any global family. -/
def SixBins (α : Type) [DecidableEq α] (k : Nat) : Prop :=
  ∀ A B D : List α, A.Nodup → B.Nodup → D.Nodup →
    A.length = k → B.length = k → D.length = k → Empty3 A B D → ∀ x y z,
    Sorts (46 * ov A B) (46 * ov A D) (46 * ov B D) x y z → bad9 k x y z →
    ∃ bins : List (List α), bins.length ≤ 6 ∧
      (∀ S, S ∈ bins → S.length ≤ budget k) ∧ Traps [A,B,D] bins

theorem profiles_of_six (U : Uniform H k) (loc : Local9 H)
    (av : Avoid H (budget k)) (six : SixBins α k) : Profiles9 H k := by
  intro A B D ha hb hd empty x y z order bad
  obtain ⟨na,la⟩ := U A ha
  obtain ⟨nb,lb⟩ := U B hb
  obtain ⟨nd,ld⟩ := U D hd
  obtain ⟨bins,len,small,traps⟩ := six A B D na nb nd la lb ld empty x y z order bad
  apply no_bin_cover loc av [A,B,D] bins (by simp) (by simp; omega) _ small traps
  simp [ha,hb,hd]

theorem spectrum_of_six (U : Uniform H k) (loc : Local9 H)
    (av : Avoid H (budget k)) (six : SixBins α k) :
    Spectrum (46*k) (33*k) (bad9 k) (pairSizes H) :=
  buildSpectrum U av (profiles_of_six U loc av six)

end Nine
