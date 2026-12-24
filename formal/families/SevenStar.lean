import Pooled

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E : List α}

def deficit (k x : Nat) := 174*x - 59*k

private theorem pieces (k x y z u v d : Nat)
    (hu : u+y+z=k) (hv : v+x+z=k) (hd : d+y+x=k)
    (ax : 87*x ≤ 59*k) (ay : 87*y ≤ 59*k) (az : 87*z ≤ 59*k)
    (test : deficit k x + deficit k y + deficit k z + 73*k ≤ 87*(x+y+z)) :
    ∃ i j l : Nat, i ≤ x ∧ j ≤ y ∧ l ≤ z ∧
      x+u+j+l ≤ target k ∧ y+v+i+l ≤ target k ∧ z+d+i+j ≤ target k ∧
      x-i+(y-j)+(z-l) ≤ target k := by
  unfold deficit at test
  let M := target k
  have floor : 73*k ≤ 87*M := by unfold M target; omega
  by_cases sm : x+y+z ≤ M
  · refine ⟨0,0,0,?_⟩
    change 73*k ≤ 87*target k at floor
    unfold M at sm
    grind
  have choose (a b c D : Nat) (u : a ≤ x) (v : b ≤ y) (w : c ≤ z)
      (lo : a+b+c ≤ D) (hi : D ≤ x+y+z) :
      ∃ i j l, a ≤ i ∧ i ≤ x ∧ b ≤ j ∧ j ≤ y ∧ c ≤ l ∧ l ≤ z ∧ i+j+l = D := by
    by_cases h : D ≤ x+b+c
    · exact ⟨D-b-c,b,c,by omega⟩
    by_cases h' : D ≤ x+y+c
    · exact ⟨x,D-x-c,c,by omega⟩
    exact ⟨x,y,D-x-y,by omega⟩
  let D := x+y+z-M
  let a := k+2*x-2*M
  let b := k+2*y-2*M
  let c := k+2*z-2*M
  have fits : a ≤ x ∧ b ≤ y ∧ c ≤ z ∧ a+b+c ≤ D := by
    unfold D a b c
    grind
  obtain ⟨i,j,l,ai,ix,bj,jy,cl,lz,sum⟩ := choose a b c D fits.1 fits.2.1
    fits.2.2.1 fits.2.2.2 (by unfold D; omega)
  refine ⟨i,j,l,ix,jy,lz,?_,?_,?_,?_⟩
  · change _ ≤ M
    unfold a at ai
    unfold D at sum
    omega
  · change _ ≤ M
    unfold b at bj
    unfold D at sum
    omega
  · change _ ≤ M
    unfold c at cl
    unfold D at sum
    omega
  · change _ ≤ M
    unfold D at sum
    omega

theorem star (ct : Counter H k) (g : Tri H B C E)
    (ax : 87*ov B E ≤ 59*k) (ay : 87*ov B C ≤ 59*k) (az : 87*ov C E ≤ 59*k) :
    87*(ov B E+ov B C+ov C E) <
      deficit k (ov B E)+deficit k (ov B C)+deficit k (ov C E)+73*k := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨d,u,v⟩ := lengths ct g
  obtain ⟨i,j,l,ix,jy,lz,a,b,c,h⟩ :=
    pieces _ _ _ _ _ _ _ u v d ax ay az (by omega)
  let X := both B E
  let Y := both B C
  let Z := both C E
  let L := X ++ lone C B E ++ Y.take j ++ Z.take l
  let M := Y ++ lone E B C ++ X.take i ++ Z.take l
  let N := Z ++ lone B C E ++ X.take i ++ Y.take j
  let O := X.drop i ++ Y.drop j ++ Z.drop l
  apply block3 ct g L M N O
  · simp only [L,List.length_append,List.length_take]; unfold X Y Z; unfold ov at a b c h ix jy lz; omega
  · simp only [M,List.length_append,List.length_take]; unfold X Y Z; unfold ov at a b c h ix jy lz; omega
  · simp only [N,List.length_append,List.length_take]; unfold X Y Z; unfold ov at a b c h ix jy lz; omega
  · simp only [O,List.length_append,List.length_drop]; unfold X Y Z; unfold ov at a b c h ix jy lz; omega
  intro x y bh ch eh
  have nx := g.empty x
  have ny := g.empty y
  have px := split_at X i x
  have py := split_at X i y
  have qx := split_at Y j x
  have qy := split_at Y j y
  have rx := split_at Z l x
  have ry := split_at Z l y
  apply Classical.byContradiction
  intro bad
  have ba : x ∈ L → y ∈ L → False := fun s t => bad ⟨L,by simp,s,t⟩
  have bb : x ∈ M → y ∈ M → False := fun s t => bad ⟨M,by simp,s,t⟩
  have bc : x ∈ N → y ∈ N → False := fun s t => bad ⟨N,by simp,s,t⟩
  have bd : x ∈ O → y ∈ O → False := fun s t => bad ⟨O,by simp,s,t⟩
  simp only [PairHits] at bh ch eh
  simp only [L,M,N,O,X,Y,Z,List.mem_append,mem_both,mem_lone] at ba bb bc bd px py qx qy rx ry
  grind

end Seven
