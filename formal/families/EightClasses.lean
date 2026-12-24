import MoreSpectrum

namespace Eight
open LocalPairs Nine LocalCover

variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {A B C D X Y Z : List α}

def Close (k : Nat) (A B : List α) : Prop := 22*k < 43 * ov A B

theorem flip_close (U : Uniform H k) (ha : H A) (hb : H B) :
    Close k A B ↔ Close k B A := by
  unfold Close
  rw [ov_comm (U A ha).1 (U B hb).1]

theorem far_small (g : Gap H k) (ha : H A) (hb : H B) (h : ¬Close k A B) :
    43 * ov A B < 8*k :=
  (g A B ha hb).resolve_right h

theorem far_empty (g : Gap H k) (profiles : Profiles H k)
    (ha : H A) (hb : H B) (hd : H D) (empty : Empty3 A B D)
    (ab : ¬Close k A B) (ad : ¬Close k A D) (bd : ¬Close k B D) : False := by
  have p := far_small g ha hb ab
  have q := far_small g ha hd ad
  have r := far_small g hb hd bd
  obtain ⟨x,y,z,order⟩ := sorted (ov A B) (ov A D) (ov B D)
  apply profiles A B D ha hb hd empty x y z order
  apply Or.inl
  rcases order.2.2 with _|_|_|_|_|_ <;> omega

theorem cannot_both (U : Uniform H k) (ha : H A) (hb : H B) (hd : H D)
    (empty : Empty3 A B D) (ad : Close k A D) (bd : Close k B D) : False := by
  obtain ⟨nd,ld⟩ := U D hd
  have h := two_in_one (B:=A) (C:=B) nd (fun t w u v => empty t u v w)
  rw [ov_comm nd (U A ha).1, ov_comm nd (U B hb).1] at h
  unfold Close at ad bd
  omega

theorem no_three_far (U : Uniform H k) (av : Avoid H (budget k))
    (profiles : Profiles H k) (ha : H A) (hb : H B) (hc : H C)
    (ab : ¬Close k A B) (ac : ¬Close k A C) (bc : ¬Close k B C) : False := by
  have g := gap U av profiles
  have small : (both A B ++ both A C ++ both B C).length ≤ budget k := by
    have p := far_small g ha hb ab
    have q := far_small g ha hc ac
    have r := far_small g hb hc bc
    simp only [budget, List.length_append]
    unfold ov at p q r
    omega
  obtain ⟨D,hd,miss⟩ := av _ small
  have f : Empty3 A B D := fun x a b => miss x (by simp [a,b])
  have e : Empty3 A C D := fun x a c => miss x (by simp [a,c])
  have t : Empty3 B C D := fun x b c => miss x (by simp [b,c])
  by_cases ad : Close k A D
  · exact far_empty g profiles hb hc hd t bc (cannot_both U ha hb hd f ad)
      (cannot_both U ha hc hd e ad)
  by_cases bd : Close k B D
  · exact far_empty g profiles ha hc hd e ac ad (cannot_both U hb hc hd t bd)
  exact far_empty g profiles ha hb hd f ab ad bd

theorem remaining {t : Nat} (nz : Z.Nodup) (miss : Apart ((diff Z Y).take t) D) :
    ov Z D ≤ ov Y D + ((diff Z Y).length - t) := by
  have sub : both Z D ⊆ both Y D ++ (diff Z Y).drop t := by
    intro x hx
    obtain ⟨xz,xd⟩ := mem_both.mp hx
    apply List.mem_append.mpr
    by_cases xy : x ∈ Y
    · exact .inl (mem_both.mpr ⟨xy,xd⟩)
    have h : x ∈ diff Z Y := mem_diff.mpr ⟨xz, xy⟩
    rw [← List.take_append_drop t (diff Z Y)] at h
    exact .inr ((List.mem_append.mp h).resolve_left fun ht => miss x ht xd)
  simpa only [ov, List.length_append, List.length_drop] using
    (clean_both nz D).length_le_of_subset sub

def spare (k : Nat) := (21*k+42)/43

theorem close_trans (U : Uniform H k) (av : Avoid H (budget k))
    (profiles : Profiles H k) (hx : H X) (hy : H Y) (hz : H Z)
    (xy : Close k X Y) (yz : Close k Y Z) : Close k X Z := by
  apply Classical.byContradiction
  intro xz
  let S := (both X Y).take (spare k)
  let T := (diff Z Y).take ((7*k+42)/43)
  have low : (S ++ T).length ≤ budget k := by
    simp only [S, T, List.length_append, List.length_take, spare, budget]
    omega
  obtain ⟨D,hd,miss⟩ := av _ low
  obtain ⟨nx,lx⟩ := U X hx
  obtain ⟨ny,ly⟩ := U Y hy
  obtain ⟨nz,lz⟩ := U Z hz
  have ms : Apart S D := fun x h => miss x (List.mem_append.mpr (.inl h))
  have mt : Apart T D := fun x h => miss x (List.mem_append.mpr (.inr h))
  have ns : S.Nodup := clean_take (clean_both nx Y) _
  have s1 := ov_bound_of_apart (A:=X) ns
    (fun _ h => (mem_both.mp (List.mem_of_mem_take h)).1) ms
  have s2 := ov_bound_of_apart (A:=Y) ns
    (fun _ h => (mem_both.mp (List.mem_of_mem_take h)).2) ms
  have len : S.length = (21*k+42)/43 := by
    unfold Close ov at xy
    exact List.length_take_of_le (by unfold spare; omega)
  have xd : ¬Close k X D := by unfold Close; omega
  have yd : ¬Close k Y D := by unfold Close; omega
  have zd : Close k Z D := Classical.byContradiction
    (no_three_far U av profiles hx hz hd xz xd)
  have ysmall := far_small (gap U av profiles) hy hd yd
  have zy := (flip_close U hy hz).mp yz
  have lhs := partition Z Y
  have rhs := remaining nz mt
  unfold Close at zd zy
  omega

def portion (k : Nat) := (17*k+42)/43

/-- All members of the selected class are far from an anchor in the other one. -/
theorem hard_class (U : Uniform H k) (av : Avoid H (budget k))
    (profiles : Profiles H k) :
    ∃ (A : List α) (F : List α → Prop), H A ∧ (∀ X, F X → H X) ∧
      (∀ X, F X → ¬Close k A X) ∧ (∀ X Y, F X → F Y → Close k X Y) ∧
      Avoid F (portion k) := by
  obtain ⟨A,ha⟩ := avoid_nonempty av
  obtain ⟨na,la⟩ := U A ha
  have low : (A.take (spare k)).length ≤ budget k := by
    simp only [spare, budget, List.length_take]; omega
  obtain ⟨Z,hz,miss⟩ := av _ low
  have az : ¬Close k A Z := by
    have h := ov_bound_of_apart (clean_take na (spare k)) (List.take_subset _ A) miss
    rw [List.length_take] at h
    unfold spare at h
    unfold Close
    omega
  let F := fun R X => H X ∧ Close k R X
  have inside : ∀ R, H R → ∀ X Y, F R X → F R Y → Close k X Y := by
    rintro R hr X Y ⟨hx,rx⟩ ⟨hy,ry⟩
    exact close_trans U av profiles hx hr hy ((flip_close U hr hx).mp rx) ry
  have outside : ∀ P R, H P → H R → ¬Close k P R → ∀ X, F R X → ¬Close k P X := by
    rintro P R hp hr pr X ⟨hx,rx⟩ px
    exact pr (close_trans U av profiles hp hx hr px ((flip_close U hr hx).mp rx))
  have hard : ¬Cover (F A) (portion k) ∨ ¬Cover (F Z) (portion k) := by
    by_cases ca : Cover (F A) (portion k)
    · apply Or.inr
      rintro ⟨T,_,lt,hitZ⟩
      obtain ⟨S,_,ls,hitA⟩ := ca
      have small : (S ++ T).length ≤ budget k := by
        unfold portion at ls lt
        simp only [budget, List.length_append]; omega
      obtain ⟨X,hx,m⟩ := av _ small
      apply no_three_far U av profiles ha hz hx az
      · intro ax
        obtain ⟨x,hS,hX⟩ := hitA X ⟨hx,ax⟩
        exact m x (List.mem_append.mpr (.inl hS)) hX
      · intro zx
        obtain ⟨x,hT,hX⟩ := hitZ X ⟨hx,zx⟩
        exact m x (List.mem_append.mpr (.inr hT)) hX
    · exact .inl ca
  rcases hard with h|h
  · exact ⟨Z,F A,hz,fun _ e => e.1,
      outside Z A hz ha (fun za => az ((flip_close U hz ha).mp za)),
      inside A ha, avoid_of_no_cover h⟩
  · exact ⟨A,F Z,ha,fun _ e => e.1,outside A Z ha hz az,
      inside Z hz, avoid_of_no_cover h⟩

end Eight
