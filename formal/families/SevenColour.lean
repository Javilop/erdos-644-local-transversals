import SevenSupply
import SevenTests

namespace Seven
open LocalCover Nine
variable {α : Type} {H : List α → Prop} {k K : Nat}
variable {B E W A : List α}

/-- A point of colour i either carries a mark or lies outside the last edge.
No point of colour i belongs to the corresponding edge of the triple. -/
def Colours (B E W A U V R I J L : List α) : Prop :=
  ∀ x, x ∈ B ∨ x ∈ E ∨ x ∈ W →
    (x ∉ W ∧ (x ∈ I ∨ x ∈ U ∧ x ∉ A)) ∨
    (x ∉ B ∧ (x ∈ J ∨ x ∈ V ∧ x ∉ A)) ∨
    (x ∉ E ∧ (x ∈ L ∨ x ∈ R ∧ x ∉ A))

set_option maxHeartbeats 1300000 in
theorem colour_bins (ct : Counter H k) (t : Tri H B E W) (ha : H A)
    (U V R I J L : List α) (col : Colours B E W A U V R I J L)
    (low : 2*target k ≤ K+1)
    (sum : U.length+V.length+R.length+I.length+J.length+L.length=K)
    (ui : K+I.length ≤ 2*target k+U.length)
    (vj : K+J.length ≤ 2*target k+V.length)
    (rl : K+L.length ≤ 2*target k+R.length) : False := by
  obtain ⟨p,q,r,pu,qv,rr,h1,h2,h3⟩ := adjust _ _ _ _ _ _ _ _ low sum ui vj rl
  let X := U.drop p ++ J ++ V.take q ++ L ++ R.take r
  let Y := V.drop q ++ I ++ U.take p ++ L ++ R.take r
  let Z := R.drop r ++ I ++ U.take p ++ J ++ V.take q
  apply block4 ct t ha X Y Z
  · simp only [X,List.length_append,List.length_drop,List.length_take]; omega
  · simp only [Y,List.length_append,List.length_drop,List.length_take]; omega
  · simp only [Z,List.length_append,List.length_drop,List.length_take]; omega
  intro x y b e w a
  have tx := t.empty x
  have ty := t.empty y
  have px := split_at U p x
  have py := split_at U p y
  have qx := split_at V q x
  have qy := split_at V q y
  have rx := split_at R r x
  have ry := split_at R r y
  have cx := col x
  have cy := col y
  apply joint3
  simp only [X,Y,Z,PairHits,List.mem_append] at b e w a ⊢
  grind (splits := 36) only

variable [DecidableEq α]

set_option maxHeartbeats 1400000 in
theorem colour (ct : Counter H k) (t : Tri H B E W) (ha : H A)
    (miss : Apart (lone W B E) A)
    (low : 2*target k ≤ K+1) (union : K+ov B E+ov B W+ov E W=3*k)
    (cuts : Cuts k K (target k) (lone B E W).length (lone E B W).length
      (lone W B E).length (ov (both B E) A) (ov (both E W) A) (ov (both B W) A)) :
    False := by
  obtain ⟨kb,ke,kw⟩ := lengths ct t
  obtain ⟨r,s,u,rw,sb,ue,one,two,three⟩ := supply kb ke kw union cuts
  let U := diff (both B E) A
  let V := diff (both E W) A ++ (lone W B E).take r
  let R := diff (both B W) A ++ (lone W B E).drop r
  let I := both (both B E) A ++ (lone B E W).take s ++ (lone E B W).take u
  let J := both (both E W) A ++ (lone E B W).drop u
  let L := both (both B W) A ++ (lone B E W).drop s
  have col : Colours B E W A U V R I J L := by
    intro x h
    have tx := t.empty x
    have ax := miss x
    have px := split_at (lone W B E) r x
    have qx := split_at (lone B E W) s x
    have rx := split_at (lone E B W) u x
    simp only [U,V,R,I,J,L,mem_both,mem_lone,mem_diff,List.mem_append] at ax px qx rx ⊢
    grind (splits := 24) only
  have x : ov (both B E) A+U.length=ov B E := partition _ _
  have y : ov (both E W) A+V.length=ov E W+r := by
    have l : ov (both E W) A+(diff (both E W) A).length=ov E W := partition _ _
    simp only [V,List.length_append,List.length_take_of_le rw]
    omega
  have z : ov (both B W) A+R.length+r=ov B W+(lone W B E).length := by
    have l : ov (both B W) A+(diff (both B W) A).length=ov B W := partition _ _
    simp only [R,List.length_append,List.length_drop]
    omega
  have i : I.length=ov (both B E) A+s+u := by
    simp only [I,ov,List.length_append,List.length_take_of_le sb,List.length_take_of_le ue]
  have j : J.length+u=ov (both E W) A+(lone E B W).length := by
    simp only [J,ov,List.length_append,List.length_drop]
    omega
  have l : L.length+s=ov (both B W) A+(lone B E W).length := by
    simp only [L,ov,List.length_append,List.length_drop]
    omega
  exact colour_bins ct t ha U V R I J L col low (by omega) (by omega) (by omega) (by omega)

end Seven
