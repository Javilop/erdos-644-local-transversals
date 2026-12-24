import SevenCore

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E : List α}

theorem pooled (ct : Counter H k) (g : Tri H B C E) :
    2*target k + (ov B E + ov B C + ov C E) ≤ 3*k+1 := by
  apply Classical.byContradiction
  intro small
  let P := both B E ++ lone B C E
  let Q := both B C ++ lone C B E
  let R := both C E ++ lone E B C
  have total : P.length + Q.length + R.length ≤ 2*target k-2 := by
    obtain ⟨b,c,e⟩ := lengths ct g
    simp only [P,Q,R,List.length_append]
    unfold ov at small b c e
    omega
  let i := P.length/2
  let j := Q.length/2
  let l := R.length/2
  let L := P.take i ++ Q.take j ++ R.take l
  let M := P.take i ++ Q.drop j ++ R.drop l
  let N := P.drop i ++ Q.take j ++ R.drop l
  let O := P.drop i ++ Q.drop j ++ R.take l
  apply block3 ct g L M N O
  · simp only [L,i,j,l,List.length_append,List.length_take]; omega
  · simp only [M,i,j,l,List.length_append,List.length_take,List.length_drop]; omega
  · simp only [N,i,j,l,List.length_append,List.length_take,List.length_drop]; omega
  · simp only [O,i,j,l,List.length_append,List.length_take,List.length_drop]; omega
  intro x y b c e
  have nx := g.empty x
  have ny := g.empty y
  have px := split_at P i x
  have py := split_at P i y
  have qx := split_at Q j x
  have qy := split_at Q j y
  have rx := split_at R l x
  have ry := split_at R l y
  apply Classical.byContradiction
  intro bad
  have a : x ∈ L → y ∈ L → False := fun u v => bad ⟨L,by simp,u,v⟩
  have d : x ∈ M → y ∈ M → False := fun u v => bad ⟨M,by simp,u,v⟩
  have f : x ∈ N → y ∈ N → False := fun u v => bad ⟨N,by simp,u,v⟩
  have h : x ∈ O → y ∈ O → False := fun u v => bad ⟨O,by simp,u,v⟩
  simp only [PairHits] at b c e
  simp only [L,M,N,O,List.mem_append] at a d f h
  simp only [P,Q,R,List.mem_append,mem_both,mem_lone] at px py qx qy rx ry
  grind

theorem sigma (ct : Counter H k) (g : Tri H B C E) :
    87*(ov B E + ov B C + ov C E) < 115*k := by
  have p := pooled ct g
  unfold target at p
  omega

end Seven
