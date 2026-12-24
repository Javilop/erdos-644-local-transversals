import SevenTests

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k l : Nat}
variable {B C E F G : List α}

/-- Actual counts, in the order of the first and second replies. -/
structure Data (k x y z h c a p q i j o l : Nat) : Prop where
  xy : y ≤ x
  hi : 87*(2*x+y) ≤ 101*k
  zlo : 87*x < 14*k+87*z
  zhi : 87*z + 45*k < 87*(x+y)
  hc : 87*h + 45*k < 87*(y+c)
  xc : x ≤ c
  chi : 87*(c+x+y) ≤ 101*k
  total : h+c+a ≤ k
  av : a+x+z ≤ k
  eq : l = h+x+y-k
  xp : x ≤ p
  phi : 87*(p+x+y) ≤ 101*k+87*l
  qhi : 87*q+45*k < 87*(y+p)
  qo : q+o+x ≤ k
  ov' : o+x+z ≤ k
  ji : 87*j+87*x ≤ 14*k+87*z+87*l
  one : 17*k+174*x+87*i < 87*(q+min a o+2*z+l)
  two : 59*k+87*x < 87*(i+o+y+z+l)
  three : 59*k < 87*(x+q+j) ∨ 45*k < 87*(i+2*j+o)

set_option maxHeartbeats 1400000 in
theorem data (ct : Counter H k) (t : Chosen H k B C E)
    (g : First H k B C E G) (f : Second H k B C E G F l) :
    Data k (ov B E) (ov B C) (ov C E) (ov B G) (ov C G)
      (ov (lone E B C) G) (ov C F) (ov B F) (ov (both B E) F)
      (ov (both C E) F) (ov (lone E B C) F) l := by
  obtain ⟨d,u,v⟩ := lengths ct t.good
  have x := t.xy
  have xy := t.low
  have zz := t.z
  have pos := positive ct t g
  have cap : 73*k ≤ 87*target k := by unfold target; omega
  have cg := private_count ct t.good g.hg g.fy
  have cf := private_count ct t.good f.hf f.fy
  have a := ov_le (lone E B C) G
  have o := ov_le (lone E B C) F
  have lq := f.eq
  have h := g.sum
  have zf := f.zhi
  have zg := g.zcut
  have xp := f.xlo
  have ph := f.phi
  have qh := f.qhi
  have b := (contacts ct t.good F).1
  rw [zero_trace f.fy] at b
  have le : 87*l + 31*k ≤ 87*ov B C := by grind
  refine ⟨x,xy,pos,zz,g.hcut,g.cle,g.cup,by grind,by grind,by grind,
    xp,ph,qh,by grind,by grind,zf,?_,?_,?_⟩
  · have one := ov_le (both (lone E B C) G) F
    change ov (both (lone E B C) G) F ≤ ov (lone E B C) G at one
    have two : ov (both (lone E B C) G) F ≤ ov (lone E B C) F := by
      apply (clean_both (clean_both (clean_lone (ct.clean t.good.eh) B C) G) F).length_le_of_subset
      intro x hx
      obtain ⟨e,xf⟩ := mem_both.mp hx
      exact mem_both.mpr ⟨(mem_both.mp e).1,xf⟩
    apply Classical.byContradiction
    intro low
    exact strong1 ct t.good g f (by grind) (by grind) (by grind)
  · apply Classical.byContradiction
    intro low
    exact strong2 ct t.good f (by grind) (by grind) (by grind)
  · apply Classical.byContradiction
    intro low
    exact strong3 ct t.good f (by grind) (by grind) (by grind) (by grind) (by grind)

end Seven
