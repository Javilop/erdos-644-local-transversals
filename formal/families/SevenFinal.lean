import SevenWitness
import SevenColour

namespace Seven
open LocalCover Nine

set_option maxHeartbeats 1500000 in
theorem final_counts {k K y x b d qB qE qW : Nat} {t e : Int}
    (hy : 31*k < 87*y) (le : 261*y ≤ 101*k) (yx : y ≤ x) (hi : 87*x ≤ 35*k)
    (kb : qB+x+b=k) (ke : qE+x+d=k) (kw : qW+b+d=k)
    (union : K+x+b+d=3*k) (hs : 87*((x:Int)+b+d)+e=115*k)
    (work : Works k (87*(y:Int)) (87*(x:Int)) e t) :
    ∃ U V Z : Nat, U ≤ x ∧ V ≤ d ∧ Z ≤ b ∧
      qW+(x-U)+(d-V)+(b-Z) ≤ target k ∧ V+Z < y ∧
      ∀ i j l : Nat, i ≤ U → j ≤ V → l ≤ Z → 87*(j+l) ≤ 28*k →
        Cuts k K (target k) qB qE qW i j l := by
  obtain ⟨U,V,Z,nu,ux,nv,vd,nz,zb,cost,small,reply⟩ :=
    finish k (87*(y:Int)) x b d e t K qB qE qW (target k)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hs work (by omega) (by omega) (by omega) (by omega) (by unfold target; omega)
  refine ⟨U.toNat,V.toNat,Z.toNat,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro i j l a f g cut
  obtain ⟨total,w,b',e',be,we,wb⟩ := reply i j l (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

variable {α : Type} {k y : Nat} {H : List α → Prop}

theorem close [DecidableEq α] (ct : Counter H k) {B E W : List α}
    (sel : Selected H k y B E W) : False := by
  obtain ⟨t,gap',hy,le,yx,hi,e,r,hs,work⟩ := sel
  obtain ⟨kb,ke,kw⟩ := lengths ct t
  let K := 3*k-ov B E-ov B W-ov E W
  have union : K+ov B E+ov B W+ov E W=3*k := by unfold K; omega
  have low : 2*target k ≤ K+1 := by have := pooled ct t; omega
  obtain ⟨U,V,Z,ux,vd,zb,cost,small,cuts⟩ :=
    final_counts hy le yx hi kb ke kw union hs work
  let S := lone W B E ++ (both B E).drop U ++ (both E W).drop V ++ (both B W).drop Z
  have fit : S.length ≤ target k := by
    simp only [S,List.length_append,List.length_drop]
    exact cost
  obtain ⟨A,ha,miss⟩ := ct.av S fit
  have m := left_apart miss
  have n := left_apart m
  have w := left_apart n
  have bound {D : List α} (nd : D.Nodup) {i : Nat} (a : Apart (D.drop i) A) :
      ov D A ≤ i := by
    have clean : (D.take i ++ D.drop i).Nodup := by rw [List.take_append_drop]; exact nd
    have h := ov_bound_of_apart (List.nodup_append.mp clean).2.1 (List.drop_subset _ D) a
    rw [List.length_drop] at h
    omega
  have i := bound (clean_both (ct.clean t.bh) _) (right_apart n)
  have j := bound (clean_both (ct.clean t.ch) _) (right_apart m)
  have l := bound (clean_both (ct.clean t.bh) _) (right_apart miss)
  have h := (contacts ct t A).2.2
  rw [zero_trace w] at h
  have cut := gap' W A t.eh ha (by omega)
  exact colour ct t ha w low union (cuts _ _ _ i j l (by omega))

theorem bound7 (hk : 0 < k) (U : Uniform H k) (loc : Local 7 H) :
    Cover H ((73*k+86)/87+1) := by
  classical
  apply Classical.byContradiction
  intro no
  have ct : Counter H k := ⟨hk,U,loc,avoid_of_no_cover no⟩
  obtain ⟨_,_,_,_,sel⟩ := select ct
  exact close ct sel

theorem erdos644_r7 (hk : 0 < k) (H : (α → Prop) → Prop)
    (U : ∀ E, H E → Cardinality E k) (loc : Property 7 H) :
    ∃ T : α → Prop, AtMost T ((73*k+86)/87+1) ∧ Transversal H T :=
  to_sets (fun u l => bound7 hk u l) H U loc

end Seven
