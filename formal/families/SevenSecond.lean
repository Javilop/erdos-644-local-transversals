import SevenFirst

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E F G : List α}

structure Second (H : List α → Prop) (k : Nat) (B C E G F : List α) (l : Nat) : Prop where
  hf : H F
  fy : Apart (both B C) F
  fxg : Apart (both (both B E) G) F
  fzg : Apart (both (both C E) G) F
  eq : l = ov B G - (lone B C E).length
  xlo : ov B E ≤ ov C F
  phi : 87*(ov C F+ov B E+ov B C) ≤ 101*k+87*l
  qhi : 87*ov B F+45*k < 87*(ov B C+ov C F)
  zhi : 87*ov (both C E) F + 87*ov B E ≤ 14*k+87*ov C E+87*l

theorem second (ct : Counter H k) (t : Chosen H k B C E) (g : First H k B C E G) :
    ∃ F l, Second H k B C E G F l := by
  obtain ⟨d,u,v⟩ := lengths ct t.good
  have pos := positive ct t g
  have x := t.xy
  have xy := t.low
  have z := t.z
  have h := g.sum
  have small : 31*k < 87*ov B C := by omega
  have nz := clean_both (ct.clean t.good.ch) E
  let l := ov B G - (lone B C E).length
  let i := max ((lone B C E).length+1) (ov B G)
  let j := (87*ov B E-14*k-87*l+86)/87
  have upper : 87*l+31*k ≤ 87*ov B C := by unfold l; omega
  have il : ov B G ≤ i ∧ (lone B C E).length < i ∧
      i ≤ (lone B C E).length+l+1 := by unfold i l; omega
  have ih : i ≤ ov B E := by have := g.hlt; unfold i; omega
  have jr : 87*ov B E ≤ 14*k+87*l+87*j ∧ 14*k+87*l+87*j < 87*ov B E+87 := by
    unfold j
    omega
  have zg := g.zcut
  obtain ⟨X,nx,sx,tx,lx⟩ := extend (A:=both B E) (S:=both (both B E) G)
    (clean_both (ct.clean t.good.bh) _) (fun _ a => (mem_both.mp a).1) i
    (by change ov (both B E) G ≤ i; rw [g.h ct t.good]; exact il.1) ih
  obtain ⟨Z,nz',sz,tz,lz⟩ := extend (A:=both C E) (S:=both (both C E) G)
    nz (fun _ a => (mem_both.mp a).1) j
    (by change ov (both C E) G ≤ j; omega) (by change j ≤ ov C E; omega)
  have size : 87*(both B C ++ X ++ Z).length < 73*k+174 := by
    rw [List.length_append,List.length_append,lx,lz]
    change 87*(ov B C+i+j) < _
    omega
  obtain ⟨F,hf,miss⟩ := ct.avoid _ size
  have fy := left_apart (left_apart miss)
  have vx := right_apart (left_apart miss)
  have vz := right_apart miss
  have zf : ov (both C E) F+j ≤ ov C E := by
    have th := ov_bound_of_apart nz' tz vz
    rw [lz] at th
    exact th
  have xf : ov (both B E) F+i ≤ ov B E := by
    have th := ov_bound_of_apart nx tx vx
    rw [lx] at th
    exact th
  obtain ⟨bf,cf,_⟩ := contacts ct t.good F
  have df := ov_le (lone B C E) F
  have uf := ov_le (lone C B E) F
  have zy := zero_trace fy
  have q : ov B F < ov B E := by omega
  have p : 87*(ov C F+ov B E+ov B C) ≤ 101*k+87*l := by omega
  have total : 87*(ov B C+ov B F+ov C F) ≤ 104*k := by omega
  have good := tri_of_miss t.good.bh t.good.ch hf fy
  have low := guard ct t.min t.large x (by omega) good q total
  have cle := two_large ct good t.large (by omega) total
  exact ⟨F,l,hf,fy,fun _ e => vx _ (sx e),fun _ e => vz _ (sz e),rfl,low,p,cle,by omega⟩

end Seven
