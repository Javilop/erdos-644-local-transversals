import SevenStar
import SevenRules
import MoreSpectrum

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E F : List α}

structure Box (k p q r h a b d : Nat) : Prop where
  hp : h ≤ p
  aq : a+q+r ≤ k
  bp : b+p+r ≤ k
  dp : d+p+q ≤ k
  all : h+a+b+d ≤ k
  tests : Rules (target k) p q r h a (k-q-r-a) b d

theorem box (ct : Counter H k) (g : Tri H B C E) (hf : H F)
    (fy : Apart (both B C) F) (fz : Apart (both C E) F) :
    Box k (ov B E) (ov B C) (ov C E) (ov (both B E) F)
      (ov (lone C B E) F) (ov (lone E B C) F) (ov (lone B C E) F) := by
  let T := both (both B E) F
  let P := diff (both B E) F
  let Q := both B C
  let R := both C E
  let A := both (lone C B E) F
  let U := diff (lone C B E) F
  let W := both (lone E B C) F
  let D := both (lone B C E) F
  have z : Forbidden (target k) T P Q R A U W D := by
    intro L M N l m n trap
    apply block4 ct g hf L M N l m n
    intro x y b c e f
    have tx := trap x y
    have ty := trap y x
    have bx := g.empty x
    have by' := g.empty y
    have qx := fy x
    have qy := fy y
    have rx := fz x
    have ry := fz y
    simp only [PairHits] at b c e f
    simp only [T,P,Q,R,A,U,W,D,mem_both,mem_lone,mem_diff] at tx ty qx qy rx ry
    by_cases h : x ∈ L ∧ y ∈ L
    · exact ⟨L,by simp,h⟩
    by_cases i : x ∈ M ∧ y ∈ M
    · exact ⟨M,by simp,i⟩
    exact ⟨N,by simp,by grind (splits := 24) only⟩
  obtain ⟨d,a,b⟩ := lengths ct g
  have pa := partition (lone C B E) F
  have px := partition (both B E) F
  have aa := ov_le (lone C B E) F
  have bb := ov_le (lone E B C) F
  have dd := ov_le (lone B C E) F
  refine ⟨ov_le _ _,by omega,by omega,by omega,?_,?_⟩
  · have total := private_count ct g hf fy
    obtain ⟨c1,c2,_⟩ := contacts ct g F
    omega
  · have h1 : T.length+P.length = ov B E := px
    have h2 : U.length = k-ov B C-ov C E-ov (lone C B E) F := by unfold U; omega
    have all := rules z
    rw [h1,h2] at all
    exact all

theorem box_traces (ct : Counter H k) (g : Tri H B C E)
    (fy : Apart (both B C) F) (fz : Apart (both C E) F) :
    ov B F = ov (both B E) F + ov (lone B C E) F ∧
    ov C F = ov (lone C B E) F ∧
    ov E F = ov (both B E) F + ov (lone E B C) F := by
  obtain ⟨s,t,u⟩ := contacts ct g F
  rw [zero_trace fy, Nat.zero_add] at s
  rw [zero_trace fy,zero_trace fz,Nat.zero_add] at t
  rw [zero_trace fz,Nat.add_zero] at u
  exact ⟨s,t,u⟩

theorem query4 (ct : Counter H k) (g : Tri H B C E)
    (i j l n : Nat)
    (size : 87*(ov B C + ov C E + i + j + l + n) < 73*k+174) :
    ∃ F, H F ∧ Apart (both B C) F ∧ Apart (both C E) F ∧
      ov (both B E) F ≤ ov B E-i ∧ ov (lone C B E) F ≤ k-ov B C-ov C E-j ∧
      ov (lone E B C) F ≤ k-ov B E-ov C E-l ∧
      ov (lone B C E) F ≤ k-ov B E-ov B C-n := by
  let S := both B C ++ both C E ++ (both B E).take i ++ (lone C B E).take j ++
    (lone E B C).take l ++ (lone B C E).take n
  have low : 87*S.length < 73*k+174 := by
    unfold ov at size
    simp only [S,List.length_append,List.length_take]
    omega
  obtain ⟨F,hf,miss⟩ := ct.avoid _ low
  obtain ⟨d,a,b⟩ := lengths ct g
  have f1 := left_apart miss
  have f2 := left_apart f1
  have f3 := left_apart f2
  have f4 := left_apart f3
  have cut {V : List α} (clean : V.Nodup) {m : Nat} (e : Apart (V.take m) F) :
      ov V F ≤ V.length - m := by
    have le := ov_bound_of_apart (clean_take clean m) (List.take_subset _ V) e
    rw [List.length_take] at le
    omega
  have u := cut (clean_lone (ct.clean g.ch) B E) (right_apart f2)
  have v := cut (clean_lone (ct.clean g.eh) B C) (right_apart f1)
  have w := cut (clean_lone (ct.clean g.bh) C E) (right_apart miss)
  exact ⟨F,hf,left_apart f4,right_apart f4,
    cut (clean_both (ct.clean g.bh) E) (right_apart f3),by omega,by omega,by omega⟩

theorem balanced (ct : Counter H k) (b : H B) (c : H C)
    (low : 87*ov B C ≤ 73*k) :
    ∃ F, Tri H B C F ∧ 87*(2*ov B F+ov B C) ≤ 101*k ∧
      87*(2*ov C F+ov B C) ≤ 101*k := by
  let n := (73*k-87*ov B C+173)/174
  have cost : ov B C+n+n ≤ target k := by unfold target n; omega
  obtain ⟨F,hf,e,bf,cf⟩ := third_edge ct.unif ct.av b c cost
  have lk : ov B C ≤ k := by simpa only [ct.len b] using ov_le B C
  unfold n at bf cf
  exact ⟨F,⟨b,c,hf,e⟩,by omega,by omega⟩

end Seven
