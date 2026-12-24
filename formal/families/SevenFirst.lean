import SevenMinimum

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E F G : List α}

structure First (H : List α → Prop) (k : Nat) (B C E G : List α) : Prop where
  hg : H G
  fy : Apart (both B C) G
  fd : Apart (lone B C E) G
  hlt : ov B G < ov B E
  cle : ov B E ≤ ov C G
  cup : 87*(ov C G + ov B E + ov B C) ≤ 101*k
  hcut : 87*ov B G + 45*k < 87*(ov B C+ov C G)
  zcut : 87*ov (both C E) G ≤ 14*k+87*ov C E-87*ov B E

theorem First.sum (f : First H k B C E G) : 87*(ov B G+ov B E) < 56*k := by
  have t := f.cup
  have h := f.hcut
  omega

theorem First.h (f : First H k B C E G) (ct : Counter H k) (t : Tri H B C E) :
    ov (both B E) G = ov B G := by
  have h := (contacts ct t G).1
  rw [zero_trace f.fy,zero_trace f.fd] at h
  omega

theorem first (ct : Counter H k) (t : Tri H B C E)
    (lo : 59*k < 174*ov B E) (ly : 59*k < 174*ov B C)
    (hi : 87*(ov B E+ov B C) ≤ 87*k)
    (keep : ∀ F, Tri H B C F → ov B F < ov B E →
      87*(ov B C+ov B F+ov C F) ≤ 104*k → ov B E ≤ ov C F) :
    ∃ G, First H k B C E G := by
  obtain ⟨d,u,_⟩ := lengths ct t
  let n := (73*k+86)/87 + ov B E - k
  let j := min (ov C E) n
  let l := n-j
  let S := both B C ++ lone B C E ++ (both B E).take 1 ++ (both C E).take j ++
    (lone C B E).take l
  have size : 87*S.length < 73*k+174 := by
    have eq : ov B C + (lone B C E).length + j + l = (73*k+86)/87 := by
      unfold l j n
      omega
    simp only [S,List.length_append,List.length_take]
    unfold ov at eq
    omega
  obtain ⟨G,hg,miss⟩ := ct.avoid _ size
  have f1 := left_apart miss
  have f2 := left_apart f1
  have f3 := left_apart f2
  have my := left_apart f3
  have md := right_apart f3
  obtain ⟨b,c,_⟩ := contacts ct t G
  rw [zero_trace my,zero_trace md] at b
  rw [zero_trace my] at c
  have x := ov_bound_of_apart (clean_take (clean_both (ct.clean t.bh) E) _)
    (List.take_subset _ _) (right_apart f2)
  have z := ov_bound_of_apart (clean_take (clean_both (ct.clean t.ch) E) _)
    (List.take_subset _ _) (right_apart f1)
  have a := ov_bound_of_apart (clean_take (clean_lone (ct.clean t.ch) B E) _)
    (List.take_subset _ _) (right_apart miss)
  rw [List.length_take] at x z a
  change _ + min 1 (ov B E) ≤ ov B E at x
  change _ + min j (ov C E) ≤ ov C E at z
  have hlt : ov B G < ov B E := by omega
  have fit : j ≤ ov C E ∧ l ≤ (lone C B E).length := by
    unfold l j n
    omega
  have sum : j+l+k = (73*k+86)/87 + ov B E := by unfold l j n; omega
  have cut : 87*(ov C G + ov B E + ov B C) ≤ 101*k := by omega
  have zcut : 87*ov (both C E) G ≤ 14*k+87*ov C E-87*ov B E := by
    have low : 73*k+87*ov B E ≤ 87*(n+k) := by unfold n; omega
    unfold j at z
    omega
  have good := tri_of_miss t.bh t.ch hg my
  have cg := keep G good hlt (by omega)
  exact ⟨G,hg,my,md,hlt,cg,cut,two_large ct good ly (by omega) (by omega),zcut⟩

theorem starts (ct : Counter H k) (base : Chosen H k B C E) :
    (∃ G, First H k B C E G) ∧ (∃ I, First H k B E C I) := by
  have g := base.good
  have large := base.large
  have low := base.low
  have le := base.xy
  have xy := (lengths ct g).1
  constructor
  · apply first ct g (by omega) large (by omega)
    exact fun _ s => guard ct base.min large le (by omega) s
  apply first ct g.ce large (by omega) (by omega)
  intro I h b _
  apply Classical.byContradiction
  intro small
  have := min_pair ct base.min h (by omega) (by omega) (by omega)
  omega

theorem positive (ct : Counter H k) (base : Chosen H k B C E) (f : First H k B C E G) :
    87*ov B E < 14*k+87*ov C E := by
  apply Classical.byContradiction
  intro no
  have cut := f.zcut
  have miss := no_trace (show ov (both C E) G = 0 by omega)
  have box' := box ct base.good f.hg f.fy miss
  obtain ⟨_,cg,_⟩ := box_traces ct base.good f.fy miss
  have eq := f.h ct base.good
  have dz := zero_trace f.fd
  have b := box'.bp
  have a := box'.aq
  have all := box'.all
  have sum := f.sum
  have le := base.xy
  have xy := base.low
  have yz := base.yz
  have z := base.z
  have large := base.large
  have max := f.cup
  have min := f.cle
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  by_cases small : 87*(ov B C + ov C E + ov B G) ≤ 73*k
  · exact box'.tests.two (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact box'.tests.three (by omega) (by omega) (by omega) (by omega)

end Seven
