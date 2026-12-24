import SevenCompare

namespace Seven
open LocalCover Nine
variable {α : Type} [DecidableEq α] {H : List α → Prop} {k : Nat}
variable {B C E G : List α}

theorem first_count (ct : Counter H k) (t : Tri H B C E) (g : First H k B C E G)
    (lo : 87*ov B E < 14*k+87*ov C E) :
    FirstCount k (ov B E) (ov B C) (ov C E) (ov B G) (ov C G)
      (ov (lone E B C) G) (ov (both C E) G) (exterior G B C E).length := by
  have cut := g.zcut
  exact ⟨private_count ct t g.hg g.fy,by omega,g.cle,g.cup,g.hcut⟩

def Selected (H : List α → Prop) (k y : Nat) (B E W : List α) : Prop :=
  Tri H B E W ∧ Gap H k y ∧ 31*k < 87*y ∧ 261*y ≤ 101*k ∧
  y ≤ ov B E ∧ 87*ov B E ≤ 35*k ∧
  ∃ eps t : Int, 87*((ov B E:Int)+ov B W+ov E W)+eps=115*k ∧
    Works k (87*(y:Int)) (87*(ov B E:Int)) eps t

set_option maxHeartbeats 1400000 in
theorem select (ct : Counter H k) : ∃ y B E W, Selected H k y B E W := by
  obtain ⟨B,C,E,t⟩ := chosen ct
  have tri := t.good
  obtain ⟨_,u,v⟩ := lengths ct tri
  obtain ⟨⟨G,g⟩,⟨I,i⟩⟩ := starts ct t
  obtain ⟨F,l,f⟩ := second ct t g
  have d := data ct t g f
  have tight := tighten d
  have xy := t.xy
  have low := t.low
  have z := t.z
  have xz := positive ct t g
  have yz : 87*ov B C < 14*k+87*ov C E := by omega
  have sz : 261*ov C E < 67*k := by omega
  have ec := ov_comm (ct.clean tri.eh) (ct.clean tri.ch)
  have flip := trace_flip (ct.clean tri.eh) (ct.clean tri.ch)
  have gc := first_count ct tri g xz
  have ic := first_count ct tri.ce i (by rw [ec]; exact yz)
  rw [ec,flip] at ic
  obtain ⟨hi,hg,hf,ri,rg,rf⟩ := prepare d tight gc ic u v
  obtain ⟨WI,eI,wI,rowI⟩ := comparison ct tri g i.hg i.fy _ hi ri
  obtain ⟨WG,eG,wG,rowG⟩ := comparison ct tri.ce i g.hg g.fy (3*k) hg
    (by rw [ec,flip,flip]; exact rg)
  obtain ⟨WF,eF,wF,rowF⟩ := comparison ct tri.ce i f.hf f.fy 0 hf
    (by rw [ec,flip,flip]; exact rf)
  rw [flip] at rowG rowF
  have og := orient ct tri g (by omega) (by omega) (by omega) sz z yz xz
  have oi (small : 87*ov B E ≤ 34*k) : 87*ov E I+14*k < 87*(ov B E+ov B I) :=
    (orient ct tri.ce i (by omega) (by omega) small (by omega) (by omega) (by omega) (by omega)).2
  have all := private_count ct tri f.hf f.fy
  have av : ov (lone C B E) I + ov B C + ov C E ≤ k := by
    have le := ov_le (lone C B E) I
    omega
  have pick := arithmetic d tight gc ic av all og oi wI.2.1 wG.2.1 rowI rowG rowF
  have gp := gap ct t.min t.large (by omega)
  rcases pick with ⟨r,h⟩|⟨r,h⟩
  · have eq := wG.2.2
    exact ⟨ov B C,B,C,WG,wG.1,gp,by omega,by omega,Nat.le_refl _,by omega,eG,r,by omega,h⟩
  have eq := wI.2.2
  have up := tight.short
  unfold offset at up
  exact ⟨ov B C,B,E,WI,wI.1,gp,by omega,by omega,xy,by omega,eI,r,by omega,h⟩

end Seven
