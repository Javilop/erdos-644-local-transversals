import SevenSecond

namespace Seven
open LocalCover Nine
variable {α : Type} {x y : α} {L M N : List α}

theorem joint2 (h : (x ∈ L ∧ y ∈ L) ∨ (x ∈ M ∧ y ∈ M)) : Joint [L,M] x y := by
  rcases h with h|h
  · exact ⟨L,by simp,h⟩
  exact ⟨M,by simp,h⟩

theorem joint3 (h : (x ∈ L ∧ y ∈ L) ∨ (x ∈ M ∧ y ∈ M) ∨ (x ∈ N ∧ y ∈ N)) :
    Joint [L,M,N] x y := by
  rcases h with h|h|h
  · exact ⟨L,by simp,h⟩
  · exact ⟨M,by simp,h⟩
  exact ⟨N,by simp,h⟩

variable [DecidableEq α] {H : List α → Prop} {k l : Nat}
variable {B C E F G : List α}

theorem strong1 (ct : Counter H k) (t : Tri H B C E) (g : First H k B C E G)
    (f : Second H k B C E G F l)
    (one : ov B E + (lone C B E).length + ov (both C E) G + ov (both C E) F ≤ target k)
    (two : ov B C + ov (both (lone E B C) G) F + ov (both C E) G ≤ target k)
    (total : ov B E + (lone C B E).length + ov (both C E) G + ov (both C E) F +
      (ov B C + ov (both (lone E B C) G) F + ov (both C E) G) +
      ov (lone B C E) F ≤ 2*target k) : False := by
  let L := both B E ++ lone C B E ++ both (both C E) G ++ both (both C E) F
  let M := both B C ++ both (both (lone E B C) G) F ++ both (both C E) G
  let S := both (lone B C E) F
  have a : L.length ≤ target k := by simp only [L,List.length_append]; exact one
  have b : M.length ≤ target k := by simp only [M,List.length_append]; exact two
  obtain ⟨I,J,eq,li,mj⟩ := twoSlots S (target k) _ _ a b
    (by simp only [L,M,List.length_append]; exact total)
  apply block5 ct t g.hg f.hf (L ++ I) (M ++ J) (by rw [List.length_append]; exact li)
    (by rw [List.length_append]; exact mj)
  intro x y bx cx ex gx fx
  have tx := t.empty x
  have ty := t.empty y
  have ax := g.fy x
  have ay := g.fy y
  have dx := g.fd x
  have dy := g.fd y
  have px := f.fy x
  have py := f.fy y
  have qx := f.fxg x
  have qy := f.fxg y
  have rx := f.fzg x
  have ry := f.fzg y
  have ix := split_test eq x
  have iy := split_test eq y
  apply joint2
  simp only [L,M,S,PairHits,mem_both,mem_lone,List.mem_append] at bx cx ex gx fx ax ay dx dy px py qx qy rx ry ix iy ⊢
  grind (splits := 24) only

theorem strong2 (ct : Counter H k) (t : Tri H B C E)
    (f : Second H k B C E G F l)
    (one : ov B C + ov (both B E) F + ov (both C E) F + ov (lone E B C) F ≤ target k)
    (two : ov C E + ov (both B E) F + (lone B C E).length ≤ target k)
    (three : ov B E + (lone C B E).length + ov (both C E) F ≤ target k) : False := by
  let L := both B C ++ both (both B E) F ++ both (both C E) F ++ both (lone E B C) F
  let M := both C E ++ both (both B E) F ++ lone B C E
  let N := both B E ++ lone C B E ++ both (both C E) F
  apply block4 ct t f.hf L M N
  · simp only [L,List.length_append]; exact one
  · simp only [M,List.length_append]; exact two
  · simp only [N,List.length_append]; exact three
  intro x y b c e h
  have tx := t.empty x
  have ty := t.empty y
  have px := f.fy x
  have py := f.fy y
  apply joint3
  simp only [L,M,N,PairHits,mem_both,mem_lone,List.mem_append] at b c e h px py ⊢
  grind (splits := 20) only

theorem strong3 (ct : Counter H k) (t : Tri H B C E)
    (f : Second H k B C E G F l)
    (one : ov B C + ov (lone E B C) F + ov (both C E) F ≤ target k)
    (two : ov C E + ov B F ≤ target k)
    (three : ov B E + (lone C B E).length + ov (both C E) F ≤ target k)
    (sum : k + ov B E + ov B F + ov (both C E) F ≤ 2*target k)
    (total : 2*k + ov (both B E) F + 2*ov (both C E) F + ov (lone E B C) F ≤ 3*target k) :
    False := by
  let L := both B C ++ both (lone E B C) F ++ both (both C E) F
  let M := both C E ++ both (lone B C E) F ++ both (both B E) F
  let N := both B E ++ lone C B E ++ both (both C E) F
  have lm : L.length = ov B C + ov (lone E B C) F + ov (both C E) F := by
    simp only [L,List.length_append,ov]
  have mn : M.length = ov C E + ov B F := by
    have bf := (contacts ct t F).1
    rw [zero_trace f.fy] at bf
    simp only [M,List.length_append]
    change ov C E + ov (lone B C E) F + ov (both B E) F = _
    omega
  have nn : N.length = ov B E + (lone C B E).length + ov (both C E) F := by
    simp only [N,List.length_append,ov]
  obtain ⟨d,u,_⟩ := lengths ct t
  obtain ⟨I,J,eq,mi,nj⟩ := twoSlots (both B C) (target k) M.length N.length
    (by omega) (by omega) (by change _ + ov B C ≤ _; omega)
  have ij : ov B C = I.length+J.length := by unfold ov; rw [eq,List.length_append]
  have bf := (contacts ct t F).1
  rw [zero_trace f.fy] at bf
  have sl := partition (lone B C E) F
  obtain ⟨P,Q,R,free,lp,mq,nr⟩ := threeSlots (diff (lone B C E) F) (target k)
    L.length _ _ (by omega) mi nj (by omega)
  apply block4 ct t f.hf (L ++ P) (M ++ I ++ Q) (N ++ J ++ R)
    (by rw [List.length_append]; exact lp)
    (by rw [List.length_append,List.length_append]; exact mq)
    (by rw [List.length_append,List.length_append]; exact nr)
  intro x y b c e h
  have tx := t.empty x
  have ty := t.empty y
  have px := f.fy x
  have py := f.fy y
  have ix := split_test eq x
  have iy := split_test eq y
  have fx := split_test free x
  have fy := split_test free y
  apply joint3
  simp only [L,M,N,PairHits,mem_both,mem_lone,mem_diff,List.mem_append] at b c e h px py ix iy fx fy ⊢
  grind (splits := 24) only

end Seven
