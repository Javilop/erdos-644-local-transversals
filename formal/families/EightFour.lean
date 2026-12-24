import EightClasses
import MinSet

namespace Eight
open Nine LocalCover
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {X Y Z W A : List α}

/-- P is X ∩ Y. The list V enumerates the union of X,Y,Z,W outside P. -/
structure Frame (k : Nat) (A X Y Z W : List α) : Prop where
  na : A.Nodup
  nx : X.Nodup
  ny : Y.Nodup
  nz : Z.Nodup
  nw : W.Nodup
  lx : X.length = k
  ly : Y.length = k
  lz : Z.length = k
  lw : W.length = k
  low : 22*k < 43*ov X Y
  high : 43*ov X Y ≤ 26*k
  ax : 43*ov A X < 8*k
  ay : 43*ov A Y < 8*k
  az : 43*ov A Z < 8*k
  aw : 43*ov A W < 8*k
  zx : ov X Y ≤ ov Z X
  zy : ov X Y ≤ ov Z Y
  wx : ov X Y ≤ ov W X
  wy : ov X Y ≤ ov W Y
  zp : ov Z (both X Y) + portion k ≤ ov X Y
  wp : ov W (both X Y) + portion k ≤ ov X Y
  empty : Empty3 (both X Y) Z W

theorem select (U : Uniform H k) (av : Avoid H (budget k)) (ex : Profiles H k) :
    ∃ A X Y Z W, H A ∧ H X ∧ H Y ∧ H Z ∧ H W ∧ Frame k A X Y Z W := by
  obtain ⟨A,F,ha,sub,far,near,hard⟩ := hard_class U av ex
  have g := gap U av ex
  have small (E) (h : F E) := far_small g ha (sub _ h) (far E h)
  let poss := fun n => ∃ X Y, F X ∧ F Y ∧ ov X Y = n
  obtain ⟨B,hb⟩ := avoid_nonempty hard
  obtain ⟨_,⟨X,Y,hx,hy,rfl⟩,minimal⟩ :=
    least_true (p:=poss) ⟨ov B B,B,B,hb,hb,rfl⟩
  have nX := sub X hx
  have nY := sub Y hy
  obtain ⟨nx,lx⟩ := U _ nX
  obtain ⟨ny,ly⟩ := U _ nY
  have low : 22*k < 43*ov X Y := near X Y hx hy
  have high : 43*ov X Y ≤ 26*k := by
    obtain ⟨D,hd,miss⟩ := hard (X.take (portion k))
      (by rw [List.length_take]; exact Nat.min_le_left _ _)
    have min := minimal _ ⟨X,D,hx,hd,rfl⟩
    have le := ov_bound_of_apart (clean_take nx _) (List.take_subset _ X) miss
    rw [List.length_take] at le
    unfold portion at le
    omega
  let P := both X Y
  have pl : P.length = ov X Y := rfl
  have np := clean_both nx Y
  have fits : portion k ≤ P.length := by unfold portion; omega
  have over : P.length - portion k ≤ portion k := by unfold portion; omega
  let j := P.length - portion k
  obtain ⟨Z,hz,mz⟩ := hard (P.take (portion k)) (by rw [List.length_take_of_le fits]; exact Nat.le_refl _)
  obtain ⟨W,hw,mw⟩ := hard (P.drop j) (by rw [List.length_drop]; unfold j; omega)
  obtain ⟨nz,lz⟩ := U _ (sub _ hz)
  obtain ⟨nw,lw⟩ := U _ (sub _ hw)
  have sz := ov_bound_of_apart (clean_take np _) (List.take_subset _ P) mz
  rw [List.length_take_of_le fits,ov_comm np nz] at sz
  have cleanDrop : (P.drop j).Nodup := by
    have h : (P.take j ++ P.drop j).Nodup := by rw [List.take_append_drop]; exact np
    exact (List.nodup_append.mp h).2.1
  have sw := ov_bound_of_apart cleanDrop (List.drop_subset _ P) mw
  rw [List.length_drop,ov_comm np nw] at sw
  have eq : P.length - j = portion k := by unfold j; omega
  rw [eq] at sw
  refine ⟨A,X,Y,Z,W,ha,nX,nY,sub _ hz,sub _ hw,
    (U _ ha).1,nx,ny,nz,nw,lx,ly,lz,lw,low,high,small X hx,small Y hy,
    small Z hz,small W hw,minimal _ ⟨Z,X,hz,hx,rfl⟩,minimal _ ⟨Z,Y,hz,hy,rfl⟩,
    minimal _ ⟨W,X,hw,hx,rfl⟩,minimal _ ⟨W,Y,hw,hy,rfl⟩,sz,sw,?_⟩
  intro v hv vz vw
  have h : v ∈ P := hv
  rw [← List.take_append_drop j P] at h
  rcases List.mem_append.mp h with h|h
  · exact mz v (List.take_subset_take_left P over h) vz
  exact mw v h vw

def Outside (X Y Z W V : List α) (k : Nat) : Prop :=
  V.Nodup ∧ Apart V (both X Y) ∧ 43*V.length + 4*(43*ov X Y) ≤ 138*k ∧
    ∀ x, (x ∈ X ∨ x ∈ Y ∨ x ∈ Z ∨ x ∈ W) → x ∉ both X Y → x ∈ V

theorem outside (f : Frame k A X Y Z W) : ∃ V, Outside X Y Z W V k := by
  let L := diff X Y ++ diff Y X ++ lone Z X Y ++ lone W X Y
  obtain ⟨V,nv,lv,mv⟩ := clean L
  refine ⟨V,nv,?_,?_,?_⟩
  · intro x hx p
    have h := (mv x).mp hx
    simp only [L,List.mem_append,mem_diff,mem_lone] at h
    obtain ⟨a,b⟩ := mem_both.mp p
    grind
  · have px := partition X Y
    have py := partition Y X
    rw [ov_comm f.ny f.nx] at py
    have z := lone_bound (B:=X) (C:=Y) f.nz
    have w := lone_bound (B:=X) (C:=Y) f.nw
    have zx := f.zx
    have zy := f.zy
    have wx := f.wx
    have wy := f.wy
    have zp := f.zp
    have wp := f.wp
    unfold portion at zp wp
    rw [f.lx] at px
    rw [f.ly] at py
    rw [f.lz] at z
    rw [f.lw] at w
    simp only [L,List.length_append] at lv
    omega
  · intro x e p
    apply (mv x).mpr
    simp only [L,List.mem_append,mem_diff,mem_lone]
    simp only [mem_both] at p
    grind

end Eight
