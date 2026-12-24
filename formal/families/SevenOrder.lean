import SevenBox

namespace Seven
open LocalCover Nine LocalPairs
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k x y z : Nat}
variable {B C E : List α}

def Realized (H : List α → Prop) (x y z : Nat) : Prop :=
  ∃ B C E, Tri H B C E ∧ ov B E = x ∧ ov B C = y ∧ ov C E = z

theorem arrange (ct : Counter H k) (g : Tri H B C E) :
    ∃ x y z, Realized H x y z ∧ Sorts (ov B C) (ov B E) (ov C E) z y x := by
  obtain ⟨z,y,x,order⟩ := sorted (ov B C) (ov B E) (ov C E)
  refine ⟨x,y,z,?_,order⟩
  have cb := ov_comm (ct.clean g.ch) (ct.clean g.bh)
  have eb := ov_comm (ct.clean g.eh) (ct.clean g.bh)
  have ec := ov_comm (ct.clean g.eh) (ct.clean g.ch)
  rcases order.2.2 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨E,B,C,g.ce.bc,ec,eb,rfl⟩
  · exact ⟨E,C,B,g.be,eb,ec,cb⟩
  · exact ⟨C,B,E,g.bc,rfl,cb,rfl⟩
  · exact ⟨B,C,E,g,rfl,rfl,rfl⟩
  · exact ⟨C,E,B,g.bc.ce,cb,rfl,eb⟩
  · exact ⟨B,E,C,g.ce,rfl,rfl,ec⟩

theorem initial (ct : Counter H k) : ∃ x y z, Realized H x y z ∧ z ≤ y ∧ y ≤ x := by
  obtain ⟨B,hb⟩ := avoid_nonempty ct.av
  obtain ⟨C,hc,m⟩ := ct.av (B.take (target k)) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have le := ov_bound_of_apart (clean_take (ct.clean hb) _) (List.take_subset _ B) m
  rw [List.length_take,ct.len hb] at le
  have bound : 87*ov B C ≤ 73*k := by unfold target at le; omega
  obtain ⟨F,g,_,_⟩ := balanced ct hb hc bound
  obtain ⟨x,y,z,r,order⟩ := arrange ct g
  exact ⟨x,y,z,r,order.1,order.2.1⟩

def MinMax (H : List α → Prop) (x y : Nat) : Prop :=
  ∀ a b c, Realized H a b c → c ≤ b → b ≤ a → x ≤ a ∧ (a=x → y ≤ b)

theorem min_max (ct : Counter H k) :
    ∃ x y z, Realized H x y z ∧ z ≤ y ∧ y ≤ x ∧ MinMax H x y := by
  obtain ⟨x,⟨y,z,real,zy,yx⟩,lo⟩ :=
    least_true (p:=fun x => ∃ y z, Realized H x y z ∧ z ≤ y ∧ y ≤ x) (initial ct)
  obtain ⟨t,⟨u,new,ut,tx⟩,second⟩ := least_true
    (p:=fun t => ∃ u, Realized H x t u ∧ u ≤ t ∧ t ≤ x) ⟨y,z,real,zy,yx⟩
  refine ⟨x,t,u,new,ut,tx,?_⟩
  intro a b c h cb ba
  exact ⟨lo _ ⟨b,c,h,cb,ba⟩,by rintro rfl; exact second _ ⟨c,h,cb,ba⟩⟩

theorem max_cut (ct : Counter H k) (min : MinMax H x y) (b : H B) (c : H C)
    (small : 87*ov B C ≤ 73*k) (below : ov B C < x ∨ ov B C = y ∧ y = x) :
    87*(2*x+ov B C) ≤ 101*k := by
  obtain ⟨F,g,u,v⟩ := balanced ct b c small
  obtain ⟨p,q,r,h,order⟩ := arrange ct g
  obtain ⟨lo,eq⟩ := min p q r h order.1 order.2.1
  unfold Sorts at order
  omega

end Seven
