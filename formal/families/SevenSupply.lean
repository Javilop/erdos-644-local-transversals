import SevenCore

namespace Seven

/-- The seven cut conditions after marking both complete private parts B and E. -/
structure Cuts (k K M qB qE qW i j l : Nat) : Prop where
  all : K+qB+qE+i+j+l ≤ 3*M
  w : k+2*i+qB+qE ≤ 2*M
  b : k+2*j+qE ≤ 2*M
  e : k+2*l+qB ≤ 2*M
  be : 2*k+qB+qE+qW+2*(j+l) ≤ 4*M
  we : 2*k+2*i+2*l+3*qB+qE ≤ 4*M
  wb : 2*k+2*i+2*j+3*qE+qB ≤ 4*M

private theorem deliver (a b c i j l : Nat)
    (hi : i ≤ b+c) (hj : j ≤ a+c) (hl : l ≤ a+b) (total : i+j+l ≤ a+b+c) :
    ∃ r s t : Nat, r ≤ a ∧ s ≤ b ∧ t ≤ c ∧
      i+s+t ≤ b+c ∧ j ≤ r+t ∧ l+r ≤ a+s := by
  let r := min (min a j) (a+b-l)
  let t := j-r
  let s := l+r-a
  refine ⟨r,s,t,?_⟩
  unfold t s r
  omega

set_option maxHeartbeats 1300000 in
theorem supply {k K M qB qE qW i j l b d x : Nat}
    (kb : qB+x+b=k) (ke : qE+x+d=k) (kw : qW+b+d=k)
    (union : K+x+b+d=3*k) (cuts : Cuts k K M qB qE qW i j l) :
    ∃ r s t : Nat, r ≤ qW ∧ s ≤ qB ∧ t ≤ qE ∧
      K+2*i+s+t ≤ 2*M+x ∧ K+2*j+qE ≤ 2*M+d+r+t ∧
      K+2*l+qB+r ≤ 2*M+b+qW+s := by
  obtain ⟨all,w,bc,ec,be,we,wb⟩ := cuts
  let A := K+2*i+qB+qE-(2*M+x)
  let B := K+2*j+qE-(2*M+d)
  let C := K+2*l+qB-(2*M+b)
  have hi : A ≤ qB+qE := by unfold A; omega
  have hj : B ≤ qW+qE := by unfold B; omega
  have hl : C ≤ qW+qB := by unfold C; omega
  have total : A+B+C ≤ qW+qB+qE := by unfold A B C; omega
  obtain ⟨r,s,t,ra,sb,tc,ia,jb,lc⟩ := deliver _ _ _ _ _ _ hi hj hl total
  unfold A at ia
  unfold B at jb
  unfold C at lc
  exact ⟨r,s,t,ra,sb,tc,by omega,by omega,by omega⟩

private theorem marks (K M a h : Nat) (low : 2*M ≤ K+1) (diff : K+h ≤ 2*M+a) :
    ∃ n : Nat, n ≤ a ∧ K+h+2*n ≤ 2*M+a ∧ 2*M+a ≤ K+h+2*n+1 :=
  ⟨(2*M+a-K-h)/2,by omega⟩

theorem adjust (K M a b c i j l : Nat)
    (low : 2*M ≤ K+1) (sum : a+b+c+i+j+l=K)
    (ai : K+i ≤ 2*M+a) (bj : K+j ≤ 2*M+b) (cl : K+l ≤ 2*M+c) :
    ∃ p q r : Nat, p ≤ a ∧ q ≤ b ∧ r ≤ c ∧
      a+j+l+q+r ≤ M+p ∧ b+i+l+p+r ≤ M+q ∧ c+i+j+p+q ≤ M+r := by
  obtain ⟨p,pa,hp,hp'⟩ := marks K M a i low ai
  obtain ⟨q,qb,hq,hq'⟩ := marks K M b j low bj
  obtain ⟨r,rc,hr,hr'⟩ := marks K M c l low cl
  exact ⟨p,q,r,pa,qb,rc,by omega,by omega,by omega⟩

end Seven
