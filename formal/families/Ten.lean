import Fill
import TenEdges

/-! Six integral bins for four edges. Every bin contains C ∩ D. A point of A
or B outside the two diagonal pieces only needs one remaining place. -/
namespace Ten
open Nine LocalCover

variable {α : Type} {k : Nat}

theorem diagonal {W X Y : List α} (hw : 150*W.length < 11*k)
    (hx : 150*X.length < 69*k) (hy : 150*Y.length < 69*k) :
    ∃ L : List (List α), L.length = 3 ∧ FitsAll L (budget k) ∧ Includes L W ∧
      150*mass L ≤ 150*(X.length + Y.length) + 151*k ∧
      Spans L X ∧ Spans L Y ∧ Together L X Y := by
  let i := X.length / 2
  let j := (20*k+149)/150
  let L0 := W ++ X ++ Y.take j
  let L1 := W ++ X.take i ++ Y.drop j
  let L2 := W ++ X.drop i ++ Y.drop j
  let L := [L0,L1,L2]
  have hits (y) (h : y ∈ Y) : y ∈ Y.take j ∨ y ∈ Y.drop j := by
    rw [← List.take_append_drop j Y] at h
    exact List.mem_append.mp h
  refine ⟨L,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro S hs
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · simp only [L0,j,budget,List.length_append,List.length_take]
      omega
    · simp only [L1,i,j,budget,List.length_append,List.length_take,List.length_drop]
      omega
    · simp only [L2,i,j,budget,List.length_append,List.length_drop]
      omega
  · intro S hs x h
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · simp [L0,h]
    · simp [L1,h]
    · simp [L2,h]
  · simp only [L,L0,L1,L2,i,j,mass_cons,mass_nil,List.length_append,List.length_take,List.length_drop]
    omega
  · exact fun _ h => ⟨L0,by simp [L],by simp [L0,h]⟩
  · intro y h
    rcases hits y h with h|h
    · exact ⟨L0,by simp [L],by simp [L0,h]⟩
    exact ⟨L1,by simp [L],by simp [L1,h]⟩
  · intro x y a b
    rcases hits y b with h|h
    · exact ⟨L0,by simp [L],by simp [L0,a],by simp [L0,h]⟩
    rw [← List.take_append_drop i X] at a
    rcases List.mem_append.mp a with a|a
    · exact ⟨L1,by simp [L],by simp [L1,a],by simp [L1,h]⟩
    exact ⟨L2,by simp [L],by simp [L2,a],by simp [L2,h]⟩

variable [DecidableEq α]

theorem cut {A C D : List α} (na : A.Nodup) :
    (both A C).length + (both (diff A C) D).length + (lone A C D).length = A.length ∧
    (both (diff A C) D).length ≤ ov A D ∧
    ∀ x, x ∈ A → x ∈ both A C ∨ x ∈ both (diff A C) D ∨ x ∈ lone A C D := by
  refine ⟨?_,?_,?_⟩
  · have a := partition A C
    have b := partition (diff A C) D
    unfold lone
    unfold ov at a b
    omega
  · apply (clean_both (clean_diff na C) D).length_le_of_subset
    intro x h
    obtain ⟨e,d⟩ := mem_both.mp h
    exact mem_both.mpr ⟨(mem_diff.mp e).1,d⟩
  · intro x a
    by_cases c : x ∈ C
    · exact .inl (mem_both.mpr ⟨a,c⟩)
    by_cases d : x ∈ D
    · exact .inr (.inl (mem_both.mpr ⟨mem_diff.mpr ⟨a,c⟩,d⟩))
    exact .inr (.inr (mem_lone.mpr ⟨⟨a,c⟩,d⟩))

theorem final_bins {A B C D : List α} (na : A.Nodup) (nb : B.Nodup)
    (la : A.length = k) (lb : B.length = k) (abc : Empty3 A B C) (abd : Empty3 A B D)
    (cd : 150*ov C D < 11*k) (ac : 150*ov A C < 69*k) (ad : 150*ov A D < 69*k)
    (bc : 150*ov B C < 69*k) (bd : 150*ov B D < 69*k) :
    ∃ M : List (List α), M.length = 6 ∧ FitsAll M (budget k) ∧ Traps [A,B,C,D] M := by
  obtain ⟨alen,al,ap⟩ := cut (C:=C) (D:=D) na
  obtain ⟨blen,bl,bp⟩ := cut (C:=C) (D:=D) nb
  unfold ov at cd ac bc
  obtain ⟨L,ll,ls,lw,lm,ax,by',xy⟩ :=
    diagonal (X:=both A C) (Y:=both (diff B C) D) cd ac (by omega)
  obtain ⟨R,rl,rs,rw',rm,ay,bx,yx⟩ :=
    diagonal (X:=both (diff A C) D) (Y:=both B C) cd (by omega) bc
  have sm : FitsAll (L ++ R) (budget k) :=
    fun S h => (List.mem_append.mp h).elim (ls S) (rs S)
  have ws : Includes (L ++ R) (both C D) :=
    fun S h => (List.mem_append.mp h).elim (lw S) (rw' S)
  have room : mass (L ++ R) + (lone A C D ++ lone B C D).length ≤
      (L ++ R).length * budget k := by
    rw [mass_append,List.length_append,List.length_append,ll,rl]
    unfold budget
    omega
  obtain ⟨M,len,size,seed,exp,span⟩ := fill sm ws room
  have lift {S} (h : S ∈ L ∨ S ∈ R) {x} (hx : x ∈ S) : ∃ T, T ∈ M ∧ x ∈ T := by
    obtain ⟨T,ht,st⟩ := exp S (List.mem_append.mpr h)
    exact ⟨T,ht,st hx⟩
  have full : Spans M (A ++ B) := by
    intro x h
    rcases List.mem_append.mp h with a|b
    · rcases ap x a with e|e|e
      · obtain ⟨S,hs,hx⟩ := ax x e
        exact lift (.inl hs) hx
      · obtain ⟨S,hs,hx⟩ := ay x e
        exact lift (.inr hs) hx
      · exact span x (List.mem_append.mpr (.inl e))
    · rcases bp x b with e|e|e
      · obtain ⟨S,hs,hx⟩ := bx x e
        exact lift (.inr hs) hx
      · obtain ⟨S,hs,hx⟩ := by' x e
        exact lift (.inl hs) hx
      · exact span x (List.mem_append.mpr (.inr e))
  let joint := fun x y => ∃ T, T ∈ M ∧ x ∈ T ∧ y ∈ T
  have rev {x y} (h : joint x y) : joint y x := by
    obtain ⟨S,hs,xa,ya⟩ := h
    exact ⟨S,hs,ya,xa⟩
  have fromW (x y) (c : x ∈ C) (d : x ∈ D) (a : PairHits x y A) (b : PairHits x y B) :
      joint x y := by
    have e : y ∈ A ++ B := by
      apply List.mem_append.mpr
      by_cases h : x ∈ A
      · exact .inr (b.resolve_left fun z => abc x h z c)
      exact .inl (a.resolve_left h)
    obtain ⟨S,hs,hy⟩ := full _ e
    exact ⟨S,hs,seed _ hs (mem_both.mpr ⟨c,d⟩),hy⟩
  have splitPair (x y) (c : x ∈ C) (d : y ∈ D)
      (a : PairHits x y A) (b : PairHits x y B) : joint x y := by
    by_cases cy : y ∈ C
    · exact rev (fromW y x cy d a.symm b.symm)
    rcases a with a|a
    · have byy := b.resolve_left (fun b => abc x a b c)
      obtain ⟨S,hs,xs,ys⟩ := xy x y (mem_both.mpr ⟨a,c⟩)
        (mem_both.mpr ⟨mem_diff.mpr ⟨byy,cy⟩,d⟩)
      obtain ⟨T,ht,st⟩ := exp S (List.mem_append.mpr (.inl hs))
      exact ⟨T,ht,st xs,st ys⟩
    · have bxx := b.resolve_right (fun b => abd y a b d)
      obtain ⟨S,hs,ys,xs⟩ := yx y x (mem_both.mpr ⟨mem_diff.mpr ⟨a,cy⟩,d⟩)
        (mem_both.mpr ⟨bxx,c⟩)
      obtain ⟨T,ht,st⟩ := exp S (List.mem_append.mpr (.inr hs))
      exact ⟨T,ht,st xs,st ys⟩
  refine ⟨M,by simp [len,ll,rl],size,?_⟩
  intro x y hit
  have a := hit A (by simp)
  have b := hit B (by simp)
  rcases hit C (by simp) with c|c <;> rcases hit D (by simp) with d|d
  · exact fromW x y c d a b
  · exact splitPair x y c d a b
  · exact rev (splitPair y x c d a.symm b.symm)
  exact rev (fromW y x c d a.symm b.symm)

omit [DecidableEq α] in
theorem bound10 {H : List α → Prop} (hk : 0 < k) (U : Uniform H k) (loc : Local 10 H) :
    Cover H (101*k/150+2) := by
  classical
  apply Classical.byContradiction
  intro no
  have av : Avoid H (budget k) := avoid_of_no_cover no
  obtain ⟨A,B,C,D,ha,hb,hc,hd,abc,abd,cd,ac,ad,bc,bd⟩ := four hk U av (profiles U loc av)
  obtain ⟨na,la⟩ := U A ha
  obtain ⟨nb,lb⟩ := U B hb
  obtain ⟨M,len,size,traps⟩ := final_bins na nb la lb abc abd cd ac ad bc bd
  apply LocalCover.no_bin_cover loc av [A,B,C,D] M (by simp) (by simp [len]) _ size traps
  simp [ha,hb,hc,hd]

omit [DecidableEq α] in
theorem erdos644_r10 (hk : 0 < k) (H : (α → Prop) → Prop)
    (U : ∀ E, H E → Cardinality E k) (loc : Property 10 H) :
    ∃ T : α → Prop, AtMost T (101*k/150+2) ∧ Transversal H T :=
  to_sets (fun u l => bound10 hk u l) H U loc

end Ten
