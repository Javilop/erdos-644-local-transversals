import SevenOrientation

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E G A W : List α}

set_option maxHeartbeats 1300000 in
theorem charge (ct : Counter H k) (t : Tri H B C E) (g : First H k B C E G)
    (hw : H W) (mx : Apart (both B E) W) (mu : Apart (lone C B E) W)
    (mz : Apart (both (both C E) G) W)
    (lo : 87*(ov (both B C) W + ov (both C E) W + ov B G) ≤ 73*k)
    (hi : 87*(ov B C + (lone E B C).length + ov (both C E) G) ≤ 73*k) :
    146*k < 87*(ov B C + ov (lone E B C) G + 2*ov (both C E) G +
      ov B G + ov B W + ov (both C E) W) := by
  let L := both B C ++ both (lone E B C) G ++ both (both C E) G
  let M := both (both B C) W ++ both (both B E) G ++ both (both C E) W
  let D := both (lone B C E) W
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  have bw := (contacts ct t W).1
  rw [zero_trace mx] at bw
  have a := ov_le (lone E B C) G
  have ll : L.length = ov B C + ov (lone E B C) G + ov (both C E) G := by
    simp only [L,ov,List.length_append]
  have mm : M.length = ov (both B C) W + ov B G + ov (both C E) W := by
    rw [← g.h ct t]
    simp only [M,ov,List.length_append]
  have dd : D.length = ov (lone B C E) W := rfl
  have overloaded : target k < L.length+D.length := by
    apply Classical.byContradiction
    intro fits
    apply block5 ct t g.hg hw (L ++ D) M (by rw [List.length_append]; omega) (by omega)
    intro x y b c e f w
    have tx := t.empty x
    have ty := t.empty y
    have ax := g.fy x
    have ay := g.fy y
    have dx := g.fd x
    have dy := g.fd y
    have px := mx x
    have py := mx y
    have qx := mu x
    have qy := mu y
    have rx := mz x
    have ry := mz y
    apply joint2
    simp only [L,M,D,PairHits,mem_both,mem_lone,List.mem_append] at b c e f w ax ay dx dy px py qx qy rx ry ⊢
    grind (splits := 24) only
  apply Classical.byContradiction
  intro small
  let N := M ++ both (both C E) G
  have nn : N.length = M.length + ov (both C E) G := by simp only [N,ov,List.length_append]
  obtain ⟨I,J,eq,li,nj⟩ := twoSlots D (target k) L.length N.length (by omega) (by omega) (by omega)
  apply block5 ct t g.hg hw (L ++ I) (N ++ J) (by rw [List.length_append]; exact li)
    (by rw [List.length_append]; exact nj)
  intro x y b c e f w
  have tx := t.empty x
  have ty := t.empty y
  have ax := g.fy x
  have ay := g.fy y
  have dx := g.fd x
  have dy := g.fd y
  have px := mx x
  have py := mx y
  have qx := mu x
  have qy := mu y
  have rx := mz x
  have ry := mz y
  have ix := split_test eq x
  have iy := split_test eq y
  apply joint2
  simp only [L,M,D,N,PairHits,mem_both,mem_lone,List.mem_append] at b c e f w ax ay dx dy px py qx qy rx ry ix iy ⊢
  grind (splits := 24) only

set_option maxHeartbeats 1200000 in
theorem pivot (ct : Counter H k) (t : Tri H B E A)
    (hw : H W) (mx : Apart (both B E) W)
    (one : 87*ov E A+14*k ≤ 87*(ov B E+ov B A))
    (two : 87*(ov B A+ov (lone A B E) W+ov (both E A) W) ≤ 73*k)
    (three : 87*(ov E A+ov (lone A B E) W+ov (both E A) W) ≤ 59*k)
    (four : 174*(ov B A+ov (lone A B E) W) ≤ 59*k) : False := by
  let i := target k - ov B A - ov (lone A B E) W - ov (both E A) W
  let L := both E A ++ lone B E A ++ (both B E).drop i
  let M := both B A ++ both (lone A B E) W ++ both (both E A) W ++ (both B E).take i
  let N := both B A ++ both (lone A B E) W ++ (both B E).drop i
  let R := diff (diff E B) (both (both E A) W)
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  have ri : R.length + ov B E + ov (both E A) W = k := by
    have sub : both (both E A) W ⊆ diff E B := by
      intro x a
      obtain ⟨h,_⟩ := mem_both.mp a
      obtain ⟨e,u⟩ := mem_both.mp h
      exact mem_diff.mpr ⟨e,fun b => t.empty x b e u⟩
    have s := partition E B
    rw [ct.len t.ch,ov_comm (ct.clean t.ch) (ct.clean t.bh)] at s
    have z := partition (diff E B) (both (both E A) W)
    rw [ov_of_sub (clean_diff (ct.clean t.ch) _)
      (clean_both (clean_both (ct.clean t.ch) _) _) sub] at z
    change ov (both E A) W + R.length = _ at z
    omega
  have d := (lengths ct t).1
  have ii : i + ov B A + ov (lone A B E) W + ov (both E A) W = target k := by
    unfold i
    omega
  have ll : L.length ≤ target k := by
    simp only [L,List.length_append,List.length_drop]
    change ov E A + (lone B E A).length + (ov B E - i) ≤ _
    omega
  have mm : M.length = ov B A + ov (lone A B E) W + ov (both E A) W + min i (ov B E) := by
    simp only [M,ov,List.length_append,List.length_take]
  have nn : N.length = ov B A + ov (lone A B E) W + (ov B E - i) := by
    simp only [N,ov,List.length_append,List.length_drop]
  obtain ⟨I,J,eq,mi,nj⟩ := twoSlots R (target k) M.length N.length (by omega) (by omega) (by omega)
  apply block4 ct t hw L (M ++ I) (N ++ J) ll (by rw [List.length_append]; exact mi)
    (by rw [List.length_append]; exact nj)
  intro x y b e a w
  have tx := t.empty x
  have ty := t.empty y
  have px := mx x
  have py := mx y
  have ix := split_test eq x
  have iy := split_test eq y
  have sx := split_at (both B E) i x
  have sy := split_at (both B E) i y
  apply joint3
  simp only [L,M,N,R,PairHits,mem_both,mem_lone,mem_diff,List.mem_append] at b e a w px py ix iy sx sy ⊢
  grind (splits := 24) only

end Seven
