import SevenCharge

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E G A : List α}

def Row (k x m n e lam eps y a h g : Nat) : Prop :=
  87*(x+m) < 87*n+14*k ∨ 59*k+2*lam < 174*(m+e) ∨
    eps+87*x+90*k < 87*n+(87*e-lam)+87*(y+a+2*g+h)

def Witness (H : List α → Prop) (k : Nat) (B E W : List α) (eps : Nat) : Prop :=
  Tri H B E W ∧ 0 < eps ∧ 87*(ov B E+ov B W+ov E W)+eps=115*k

structure Ready (k x y z u v g j lam : Nat) : Prop where
  low : 87*(x+u+g+j)+lam ≤ 73*k
  high : 73*k ≤ 87*(x+u+z)+lam
  bins : 87*(y+v+g) ≤ 73*k
  small : 87*v ≤ 39*k
  lam : lam ≤ 3*k

set_option maxHeartbeats 1500000 in
theorem comparison (ct : Counter H k) (t : Tri H B C E) (g : First H k B C E G)
    (ha : H A) (ma : Apart (both B E) A) (lam : Nat)
    (m : 87*ov B A ≤ 25*k)
    (bounds : Ready k (ov B E) (ov B C) (ov C E) (lone C B E).length
      (lone E B C).length (ov (both C E) G) (ov (both C E) A) lam) :
    ∃ W eps, Witness H k B E W eps ∧ Row k (ov B E) (ov B A) (ov E A)
      (exterior A B E C).length lam eps (ov B C) (ov (lone E B C) G)
      (ov B G) (ov (both C E) G) := by
  obtain ⟨low,high,bins,v,lam'⟩ := bounds
  let Z := both C E
  let Y := both B C
  let X := both B E
  let U := lone C B E
  let O := exterior A B E C
  let n := (73*k - 87*(ov B E+U.length) - lam + 86)/87
  let r := (lam+86)/87
  have nr : 87*(ov B E+U.length+n) + lam < 73*k+87 ∧
      73*k ≤ 87*(ov B E+U.length+n)+lam := by unfold n U; omega
  have rr : 87*r < lam+87 ∧ lam ≤ 87*r := by unfold r; omega
  have sub : both Z G ++ both Z A ⊆ Z := by
    intro x h
    rcases List.mem_append.mp h with e|e
    · exact (mem_both.mp e).1
    exact (mem_both.mp e).1
  obtain ⟨T,nt,inc,sub',len⟩ := extend (clean_both (ct.clean t.ch) E) sub n
    (by rw [List.length_append]; change ov (both C E) G+ov (both C E) A ≤ n
        unfold U at nr; omega)
    (by change n ≤ ov C E; unfold n U; omega)
  have size : 87*(X ++ U ++ T ++ O.take r).length < 73*k+174 := by
    simp only [List.length_append,List.length_take,len]
    change 87*(ov B E + _ + _ + _) < _
    omega
  obtain ⟨W,hw,miss⟩ := ct.avoid _ size
  have mt := right_apart (left_apart miss)
  have mu := right_apart (left_apart (left_apart miss))
  have mx := left_apart (left_apart (left_apart miss))
  have mz : Apart (both Z G) W := fun _ h => mt _ (inc (List.mem_append.mpr (.inl h)))
  have az : Apart (both Z A) W := fun _ h => mt _ (inc (List.mem_append.mpr (.inr h)))
  have delta : 87*ov (lone A B E) W ≤ 87*O.length - lam := by
    have no := clean_diff (clean_lone (ct.clean ha) B E) C
    have q := ov_bound_of_apart (clean_take no r) (List.take_subset _ O) (right_apart miss)
    have eq : ov (lone A B E) W = ov O W := by
      apply trace_eq (clean_lone (ct.clean ha) _ _) no
      intro x
      have u := mu x
      simp only [U,mem_lone,mem_diff] at u ⊢
      grind
    rw [List.length_take] at q
    change ov O W + min r O.length ≤ O.length at q
    omega
  have nu : ov (both E A) W ≤ ov (lone E B C) W := by
    apply (clean_both (clean_both (ct.clean t.eh) A) W).length_le_of_subset
    intro x h
    have u := az x
    have b := mx x
    simp only [Z,X,mem_lone,mem_both] at h u b ⊢
    grind
  have bound : 87*(ov Y W + ov Z W + ov B G) ≤ 73*k := by
    have z := ov_bound_of_apart nt sub' mt
    rw [len] at z
    change ov Z W+n ≤ ov C E at z
    have y : ov Y W ≤ ov B C := ov_le Y W
    have u := (lengths ct t).2.1
    have h := g.sum
    unfold U at nr
    omega
  have heavy := charge ct t g hw mx mu mz bound bins
  have tri := tri_of_miss t.bh t.eh hw mx
  have s := sigma ct tri
  let eps := 115*k - 87*(ov B E+ov B W+ov E W)
  have eq : 87*(ov B E+ov B W+ov E W)+eps=115*k := by unfold eps; omega
  refine ⟨W,eps,⟨tri,by omega,eq⟩,?_⟩
  have vw := ov_le (lone E B C) W
  have ew := (contacts ct t W).2.2
  rw [zero_trace mx] at ew
  apply Classical.byContradiction
  intro no
  unfold Row at no
  unfold O at delta
  exact pivot ct (tri_of_miss t.bh t.eh ha ma) hw mx
    (by grind) (by grind) (by grind) (by grind)

end Seven
