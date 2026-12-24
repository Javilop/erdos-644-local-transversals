import SevenData

namespace Seven
open LocalCover Nine LocalPairs
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E G : List α}

theorem either_large (ct : Counter H k) (t : Tri H B C E)
    (a : 261*ov B E ≤ 118*k) (b : 261*ov B C ≤ 118*k)
    (c : 261*ov C E ≤ 118*k) :
    59*k < 174*ov C E ∨ 59*k < 174*ov B E := by
  obtain ⟨p,q,r,⟨B',C',E',g,rfl,rfl,rfl⟩,ord⟩ := arrange ct t
  have cap : 261*ov B' E' ≤ 118*k := by unfold Sorts at ord; omega
  have mid := middle ct g ord.2.1 ord.1 (by omega)
  unfold Sorts at ord
  omega

set_option maxHeartbeats 1200000 in
theorem orient (ct : Counter H k) (t : Tri H B C E) (g : First H k B C E G)
    (x : 31*k < 87*ov B E) (_y : 31*k < 87*ov B C) (le : 87*ov B C ≤ 34*k)
    (z : 261*ov C E < 67*k) (zz : 87*ov C E + 45*k < 87*(ov B E+ov B C))
    (yz : 87*ov B C < 14*k+87*ov C E) (xz : 87*ov B E < 14*k+87*ov C E) :
    70*k < 87*(ov B C + ov C E + ov B G) ∧
    87*ov C G + 14*k < 87*(ov B C+ov B G) := by
  have cg := g.cup
  suffices h : 70*k < 87*(ov B C + ov C E + ov B G) by exact ⟨h,by omega⟩
  apply Classical.byContradiction
  intro low
  let n := (73*k+86)/87 - ov B C - ov C E
  have pt := partition B C
  rw [ct.len t.bh] at pt
  have sub : both B G ⊆ diff B C := by
    intro x h
    obtain ⟨b,e⟩ := mem_both.mp h
    exact mem_diff.mpr ⟨b,fun c => g.fy x (mem_both.mpr ⟨b,c⟩) e⟩
  obtain ⟨T,nt,inc,sub',len⟩ := extend (clean_diff (ct.clean t.bh) _) sub n
    (by change ov B G ≤ n; unfold n; omega) (by unfold n; omega)
  have size : 87*(both B C ++ both C E ++ T).length < 73*k+174 := by
    rw [List.length_append,List.length_append,len]
    change 87*(ov B C + ov C E + n) < _
    unfold n
    omega
  obtain ⟨A,ha,miss⟩ := ct.avoid _ size
  have my := left_apart (left_apart miss)
  have mz := right_apart (left_apart miss)
  have bg : Apart (both B G) A := fun _ h => right_apart miss _ (inc h)
  have ba : 87*ov B A ≤ 14*k+87*ov C E := by
    have cut := ov_bound_of_apart nt sub' (right_apart miss)
    have eq : ov B A = ov (diff B C) A := by
      apply trace_eq (ct.clean t.bh) (clean_diff (ct.clean t.bh) _)
      intro x
      have m := my x
      simp only [mem_both,mem_diff] at m ⊢
      grind
    unfold n at len
    omega
  obtain ⟨b,c,_⟩ := box_traces ct t my mz
  have bx := box ct t ha my mz
  have ca := bx.aq
  have good := tri_of_miss t.bh t.ch ha my
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  rcases either_large ct good (by omega) (by omega) (by omega) with big|big
  · have cut := two_large ct good (by omega) big (by omega)
    have bound := bx.bp
    exact bx.tests.three (by grind) (by grind) (by grind) (by grind)
  · have cut := two_large ct good.bc (by rw [ov_comm (ct.clean t.ch) (ct.clean t.bh)]; omega)
      big (by rw [ov_comm (ct.clean t.ch) (ct.clean t.bh)]; omega)
    have tri := (tri_of_miss t.bh t.ch g.hg g.fy).bc
    have bx' := box ct tri ha (flip_miss my) bg
    obtain ⟨c',b',_⟩ := box_traces ct tri (flip_miss my) bg
    have all := bx'.all
    have tot := bx'.aq
    have cb := ov_comm (ct.clean t.ch) (ct.clean t.bh)
    exact bx'.tests.two (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)

end Seven
