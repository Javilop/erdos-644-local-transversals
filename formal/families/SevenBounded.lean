import SevenOrder

namespace Seven
open LocalCover Nine LocalPairs
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k x y : Nat}
variable {B C E : List α}

theorem smaller (ct : Counter H k) (min : MinMax H x y) (le : 174*x ≤ 101*k)
    {A F : List α} (ha : H A) (hf : H F) (s : ov A F < x) :
    87*(2*x+ov A F) ≤ 101*k :=
  max_cut ct min ha hf (by omega) (.inl s)

private theorem side1 (ct : Counter H k) (g : Tri H B C E)
    (min : MinMax H (ov B E) (ov B C)) (zy : ov C E ≤ ov B C)
    (cut : 87*(2*ov B E+ov B C) ≤ 101*k)
    (high : 45*k+87*ov B C ≤ 87*ov B E) : False := by
  obtain ⟨F,hf,fy,fz,h,a,_,_⟩ :=
    query4 ct g (ov B E) ((73*k+86)/87-ov B E-ov B C-ov C E) 0 0 (by omega)
  have zero := Nat.eq_zero_of_le_zero (by simpa using h :
    ov (both B E) F ≤ 0)
  have t := box ct g hf fy fz
  obtain ⟨bd,_,eb⟩ := box_traces ct g fy fz
  have b := t.bp
  have d := t.dp
  have pos := ct.pos
  have cb := smaller ct min (by omega) g.eh hf (by omega)
  have cd := smaller ct min (by omega) g.bh hf (by omega)
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  have low : 87*ov (lone C B E) F ≤ 87*ov B E+14*k := by omega
  clear h a
  by_cases pa : ov B E + ov (lone C B E) F ≤ target k
  · exact t.tests.plain zero pa (by omega) (by omega)
  exact t.tests.separate zero (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem side2 (ct : Counter H k) (g : Tri H B C E)
    (min : MinMax H (ov B E) (ov B C)) (zy : ov C E ≤ ov B C)
    (cut : 87*(2*ov B E+ov B C) ≤ 101*k)
    (high : 118*k < 261*ov B E)
    (small : 87*ov B E < 45*k+87*ov B C) : False := by
  obtain ⟨f,_,_⟩ := lengths ct g
  let n := (lone B C E).length
  let j := (73*k+86)/87-(ov B C+ov C E+n)
  have size : 87*(ov B C + ov C E + 1 + j+0+n) < 73*k+174 := by
    unfold j n
    omega
  obtain ⟨F,hf,fy,fz,h,a,_,d⟩ := query4 ct g 1 j 0 n size
  have dz : ov (lone B C E) F = 0 := by
    clear size a
    unfold n at d
    omega
  have capA : 87*(ov (lone C B E) F + ov B E + ov B C) ≤ 101*k := by
    clear size d
    have jsize : 73*k ≤ 87*(ov B C+ov C E+n+j) := by
      unfold j; omega
    unfold n at jsize
    omega
  clear size a d
  have t := box ct g hf fy fz
  obtain ⟨bd,ca,eb⟩ := box_traces ct g fy fz
  have big : ov B E ≤ ov (lone C B E) F := by
    obtain ⟨u,v,w,real,order⟩ := arrange ct (tri_of_miss g.bh g.ch hf fy)
    have le := (min u v w real order.1 order.2.1).1
    unfold Sorts at order
    omega
  have tot := t.all
  have aq := t.aq
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  apply t.tests.freeR dz (by omega) (by omega)
  by_cases l : 87*ov B E < 45*k
  · omega
  have pos := ct.pos
  have gap := smaller ct min (by omega) g.eh hf (by omega)
  omega

theorem bounded (ct : Counter H k) :
    ∃ x y z, Realized H x y z ∧ z ≤ y ∧ y ≤ x ∧ 261*x ≤ 118*k := by
  obtain ⟨_,_,_,⟨B,C,E,g,rfl,rfl,rfl⟩,zy,yx,min⟩ := min_max ct
  have le := (lengths ct g).1
  have cut := max_cut ct min g.bh g.ch (by omega) (by omega)
  refine ⟨_,_,_,⟨B,C,E,g,rfl,rfl,rfl⟩,zy,yx,?_⟩
  apply Classical.byContradiction
  intro hi
  by_cases big : 45*k+87*ov B C ≤ 87*ov B E
  · exact side1 ct g min zy cut big
  exact side2 ct g min zy cut (by omega) (by omega)

end Seven
