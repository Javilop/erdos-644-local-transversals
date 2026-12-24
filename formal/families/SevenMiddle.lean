import SevenBox

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E F : List α}

theorem flip_miss (h : Apart (both B E) F) : Apart (both E B) F :=
  fun x e => h x (mem_both.mpr (mem_both.mp e).symm)

theorem no_trace (z : ov B E = 0) : Apart B E := by
  intro x b e
  have m := mem_both.mpr ⟨b,e⟩
  have h : both B E = [] := List.eq_nil_of_length_eq_zero z
  rw [h] at m
  exact List.not_mem_nil m

theorem tiny (ct : Counter H k) (g : Tri H B C E) (hf : H F)
    (fx : Apart (both B E) F) (fy : Apart (both B C) F) (fz : Apart (both C E) F)
    (xp : 87*ov B E ≤ 14*k) (yp : 87*ov B C ≤ 14*k) (_zp : 87*ov C E ≤ 14*k) :
    ov B E + ov (lone C B E) F ≤ target k := by
  have all := box ct g hf fy fz
  have a := all.aq
  have tot := all.all
  have h := zero_trace fx
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  apply Classical.byContradiction
  intro no
  exact all.tests.separate h (by omega) (by omega) (by omega) (by omega) (by omega)

theorem tiny_false (ct : Counter H k) (g : Tri H B C E)
    (xp : 87*ov B E ≤ 14*k) (yp : 87*ov B C ≤ 14*k) (zp : 87*ov C E ≤ 14*k) : False := by
  obtain ⟨F,hf,fy,fz,e,_,_,_⟩ := query4 ct g (ov B E) 0 0 0 (by omega)
  have fx := no_trace (Nat.eq_zero_of_le_zero (by simpa using e :
    ov (both B E) F ≤ 0))
  apply (box ct g hf fy fz).tests.plain (zero_trace fx)
  · exact tiny ct g hf fx fy fz xp yp zp
  · exact tiny ct g.ce hf fy fx (flip_miss fz) yp xp
      (by rw [ov_comm (ct.clean g.eh) (ct.clean g.ch)]; exact zp)
  · exact tiny ct g.bc hf fz (flip_miss fy) fx zp
      (by rw [ov_comm (ct.clean g.ch) (ct.clean g.bh)]; exact yp) xp

private theorem middle_arith (k p q r h a b d : Nat)
    (high : 14*k < 87*p) (bound : 3*(87*p) ≤ 118*k) (qq : 174*q ≤ 59*k)
    (order : r ≤ q) (_size : 87*(p+q+r) ≤ 73*k ∨ 87*(p+q+r) ≤ 174*p+14*k)
    (box : Box k p q r h a b d)
    (lh : h ≤ p-((73*k+86)/87-q-r))
    (lb : b ≤ k-p-r-((73*k+86)/87-p-q-r)) : False := by
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  have ar := box.aq
  have br := box.bp
  have dr := box.dp
  have tot := box.all
  have hh : h=0 ∧ 87*b ≤ 14*k+87*q ∨ 87*(p+q+r) > 73*k ∧ 87*h+73*k ≤ 87*(p+q+r) := by
    by_cases sm : 87*(p+q+r) ≤ 73*k
    · exact .inl ⟨by clear lb; omega, by clear lh; omega⟩
    · clear lb
      exact .inr ⟨by omega,by omega⟩
  clear lh lb
  have vals : 87*(q+h+b) ≤ 73*k ∧ 87*(r+h+d) ≤ 73*k := by
    omega
  have qfit : h+q+b ≤ target k := by omega
  have rfit : h+r+d ≤ target k := by omega
  by_cases pa : p+a ≤ target k
  · by_cases zero : h = 0
    · exact box.tests.plain zero pa (by omega) (by omega)
    exact box.tests.one qfit rfit pa (by omega)
  clear hh
  by_cases l : p+a+h+q+b ≤ 2*target k
  · by_cases r' : p+a+h+r+d ≤ 2*target k
    · exact box.tests.extra (by omega) (by omega) l r' (by omega)
    exact box.tests.foldQ rfit (by omega) (by omega) (by omega)
  exact box.tests.foldR qfit (by omega) (by omega) (by omega)

theorem middle (ct : Counter H k) (g : Tri H B C E)
    (xy : ov B C ≤ ov B E) (yz : ov C E ≤ ov B C)
    (bound : 3*(87*ov B E) ≤ 118*k) : 59*k < 174*ov B C := by
  apply Classical.byContradiction
  intro low
  by_cases tinyX : 87*ov B E ≤ 14*k
  · exact tiny_false ct g tinyX (by omega) (by omega)
  have ss := star ct g (by omega) (by omega) (by omega)
  unfold deficit at ss
  obtain ⟨F,hf,fy,fz,h,_,b,_⟩ :=
    query4 ct g (min (ov B E) ((73*k+86)/87 - ov B C - ov C E)) 0
      ((73*k+86)/87-ov B E-ov B C-ov C E) 0 (by clear ss; omega)
  have size : 87*(ov B E+ov B C+ov C E) ≤ 73*k ∨
      87*(ov B E+ov B C+ov C E) ≤ 174*ov B E+14*k := by
    clear h b
    omega
  clear ss
  exact middle_arith _ _ _ _ _ _ _ _ (by omega) bound (by omega) yz
    size (box ct g hf fy fz) (by clear b; omega) b

end Seven
