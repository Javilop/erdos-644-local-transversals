import EightSplit

namespace Eight
open Nine LocalCover
variable {α : Type} [DecidableEq α] {k : Nat} {A X Y Z W : List α}

set_option maxHeartbeats 600000 in
theorem final_bins (f : Frame k A X Y Z W) :
    ∃ B C D : List α, B.length ≤ budget k ∧ C.length ≤ budget k ∧ D.length ≤ budget k ∧
      Traps [A,X,Y,Z,W] [B,C,D] := by
  let P := both X Y
  let S := lone P Z W
  let Solo := lone (both A Z) W P
  let I := both (both A Z) W
  obtain ⟨V,nv,out,vsize,inV⟩ := outside f
  have np : P.Nodup := clean_both f.nx _
  have ns : Solo.Nodup := clean_diff (clean_diff (clean_both f.na Z) W) P
  have sub : Solo ⊆ V := by
    intro x h
    obtain ⟨⟨az,_⟩,p⟩ := mem_lone.mp h
    exact inV _ (.inr (.inr (.inl (mem_both.mp az).2))) p
  have split : Solo.length + I.length ≤ ov A Z := by
    have le := partition (both A Z) W
    have lo := partition (diff (both A Z) W) P
    unfold Solo I lone ov
    unfold ov at le lo
    omega
  let q := ov X Y + ov A W + Solo.length - budget k
  obtain ⟨fit,third,first,second,all⟩ :=
    room k (ov X Y) (ov A X) (ov A Y) (ov A Z) (ov A W) Solo.length I.length V.length q
      f.low f.high f.ax f.ay f.az f.aw split vsize (ns.length_le_of_subset sub) rfl
  have transfer : q ≤ S.length := by
    have eq := lone_count np f.empty
    have a := f.zp
    have b := f.wp
    rw [ov_comm f.nz np] at a
    rw [ov_comm f.nw np] at b
    change S.length + ov P Z + ov P W = ov X Y at eq
    change ov P Z + portion k ≤ ov X Y at a
    change ov P W + portion k ≤ ov X Y at b
    omega
  let T := S.take q
  let E := if q = 0 then [] else I
  let L := both A X ++ T ++ E
  let M := both A Y
  let D := diff P T ++ both A W ++ Solo
  let R := diff V Solo
  have tsub : T ⊆ P := by
    intro x h
    exact (mem_lone.mp (List.mem_of_mem_take h)).1.1
  have nt : T.Nodup := clean_take (clean_diff (clean_diff np Z) W) _
  have tl : T.length = q := List.length_take_of_le transfer
  have ll : L.length = ov A X + q + (if q=0 then 0 else I.length) := by
    simp only [L,List.length_append,tl,E]
    by_cases h : q=0 <;> simp [h,ov]
  have ml : M.length = ov A Y := rfl
  have dl : D.length ≤ budget k := by
    have ep := partition P T
    rw [ov_of_sub np nt tsub,tl] at ep
    change q + (diff P T).length = ov X Y at ep
    simp only [D,List.length_append]
    change (diff P T).length + ov A W + Solo.length ≤ budget k
    omega
  have rl : R.length = V.length - Solo.length := by
    have vr := partition V Solo
    rw [ov_of_sub nv ns sub] at vr
    unfold R
    omega
  have outsideR : Apart R (both X Y) := fun x h => out x (mem_diff.mp h).1
  obtain ⟨B,C,bl,cl,lb,mc,placed⟩ :=
    split_two f.nx f.ny f.lx f.ly (clean_diff nv Solo) outsideR L M (budget k)
      (by rw [ll]; exact first) (by rw [ml]; exact second)
      (by rw [ll,ml,rl]; exact all)
  have seed (x : α) (a : x ∈ A) (zw : x ∈ Z ∨ x ∈ W) : x ∈ D := by
    by_cases w : x ∈ W
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (mem_both.mpr ⟨a,w⟩))))
    have z := zw.resolve_right w
    by_cases p : x ∈ P
    · have h : x ∉ T := fun ht => (mem_lone.mp (List.mem_of_mem_take ht)).1.2 z
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (mem_diff.mpr ⟨p,h⟩))))
    exact List.mem_append.mpr (.inr (mem_lone.mpr ⟨⟨mem_both.mpr ⟨a,z⟩,w⟩,p⟩))
  have pair (x y : α) (a : x ∈ A) (hx : PairHits x y X) (hy : PairHits x y Y)
      (hz : PairHits x y Z) (hw : PairHits x y W) :
      ∃ U, U ∈ [B,C,D] ∧ x ∈ U ∧ y ∈ U := by
    by_cases p : y ∈ P
    · by_cases yt : y ∈ T
      · obtain ⟨⟨_,nz⟩,nw⟩ := mem_lone.mp (List.mem_of_mem_take yt)
        have ne : q ≠ 0 := by
          intro h
          simp [T,h] at yt
        have xi : x ∈ I := mem_both.mpr ⟨mem_both.mpr ⟨a,hz.resolve_right nz⟩,hw.resolve_right nw⟩
        have xe : x ∈ E := by simpa only [E,ite_eq_right ne] using xi
        exact ⟨B,by simp,lb (List.mem_append.mpr (.inr xe)),
          lb (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr yt))))⟩
      have zw : x ∈ Z ∨ x ∈ W := by
        by_cases z : x ∈ Z
        · exact .inl z
        exact .inr (hw.resolve_right (f.empty y p (hz.resolve_left z)))
      exact ⟨D,by simp,seed x a zw,
        List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (mem_diff.mpr ⟨p,yt⟩))))⟩
    by_cases s : y ∈ Solo
    · have w := (mem_lone.mp s).1.2
      exact ⟨D,by simp,seed x a (.inr (hw.resolve_right w)),List.mem_append.mpr (.inr s)⟩
    have union : y ∈ X ∨ y ∈ Y ∨ y ∈ Z ∨ y ∈ W := by
      by_cases ex : y ∈ X
      · exact .inl ex
      by_cases ey : y ∈ Y
      · exact .inr (.inl ey)
      by_cases ez : y ∈ Z
      · exact .inr (.inr (.inl ez))
      have xp := mem_both.mpr ⟨hx.resolve_right ex,hy.resolve_right ey⟩
      exact .inr (.inr (.inr (hw.resolve_left (f.empty x xp (hz.resolve_right ez)))))
    have yr : y ∈ R := mem_diff.mpr ⟨inV _ union p,s⟩
    rcases placed _ yr with ⟨yb,nx⟩|⟨yc,ny⟩
    · have xx := mem_both.mpr ⟨a,hx.resolve_right nx⟩
      exact ⟨B,by simp,lb (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl xx)))),yb⟩
    · exact ⟨C,by simp,mc (mem_both.mpr ⟨a,hy.resolve_right ny⟩),yc⟩
  refine ⟨B,C,D,bl,cl,dl,?_⟩
  intro x y hit
  have hx := hit X (by simp)
  have hy := hit Y (by simp)
  have hz := hit Z (by simp)
  have hw := hit W (by simp)
  rcases hit A (by simp) with a|a
  · exact pair x y a hx hy hz hw
  obtain ⟨U,hu,yu,xu⟩ := pair y x a hx.symm hy.symm hz.symm hw.symm
  exact ⟨U,hu,xu,yu⟩

omit [DecidableEq α] in
theorem bound8 {H : List α → Prop} (U : Uniform H k) (loc : Local 8 H) :
    Cover H (34*k/43+2) := by
  classical
  apply Classical.byContradiction
  intro no
  have av : Avoid H (budget k) := avoid_of_no_cover no
  obtain ⟨A,X,Y,Z,W,ha,hx,hy,hz,hw,f⟩ := select U av (profiles U loc av)
  obtain ⟨B,C,D,bl,cl,dl,traps⟩ := final_bins f
  apply LocalCover.no_bin_cover loc av [A,X,Y,Z,W] [B,C,D] (by simp) (by simp) _ _ traps
  · simp [ha,hx,hy,hz,hw]
  · simp [bl,cl,dl]

omit [DecidableEq α] in
theorem erdos644_r8 (H : (α → Prop) → Prop)
    (U : ∀ E, H E → Cardinality E k) (loc : Property 8 H) :
    ∃ T : α → Prop, AtMost T (34*k/43+2) ∧ Transversal H T :=
  to_sets (fun u l => bound8 u l) H U loc

end Eight
