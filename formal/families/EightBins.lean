import EightLoads
import Parts

namespace Eight
open LocalCover LocalPairs
variable {α : Type}

set_option maxHeartbeats 1000000 in
theorem placeI (k : Nat) (X Y Z A B C : List α)
    (w : AmountsI k X.length Y.length Z.length A.length B.length C.length) :
    Slices 5 (budget k) X Y Z A B C := by
  obtain ⟨y1,y2,z1,z2,a1,a2,b1,b2,c1,c2,c3,
    ly,lz,la,lb,lc,t0,t1,t2,t3,t4⟩ := w
  obtain ⟨Y1,Y2,hy1,hy2,ey⟩ :=
    pieces2 Y y1 y2 ly
  obtain ⟨Z1,Z2,hz1,hz2,ez⟩ :=
    pieces2 Z z1 z2 lz
  obtain ⟨A1,A2,ha1,ha2,ea⟩ :=
    pieces2 A a1 a2 la
  obtain ⟨B1,B2,hb1,hb2,eb⟩ :=
    pieces2 B b1 b2 lb
  obtain ⟨C1,C2,C3,hc1,hc2,hc3,ec⟩ :=
    pieces3 C c1 c2 c3 lc
  let L0 := X ++ Z1 ++ Z2 ++ A1 ++ C1
  let L1 := Y1 ++ Z1 ++ C3
  let L2 := Y1 ++ Y2 ++ Z2 ++ B1 ++ C3
  let L3 := Y2 ++ Z1 ++ Z2 ++ C2
  let L4 := X ++ Y1 ++ Y2 ++ A2 ++ B2
  refine ⟨[L0,L1,L2,L3,L4],by simp,?_,?_,?_,?_,?_,?_,?_⟩
  · intro S hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · simpa only [L0,List.length_append,hz1,hz2,ha1,hc1] using t0
    · simpa only [L1,List.length_append,hy1,hz1,hc3] using t1
    · simpa only [L2,List.length_append,hy1,hy2,hz2,hb1,hc3] using t2
    · simpa only [L3,List.length_append,hy2,hz1,hz2,hc2] using t3
    · simpa only [L4,List.length_append,hy1,hy2,ha2,hb2] using t4
  · intro u v hu hv
    simp only [ey,List.mem_append] at hv
    rcases hv with hv|hv
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
  · intro u v hu hv
    simp only [ez,List.mem_append] at hv
    rcases hv with hv|hv
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
  · intro u v hu hv
    simp only [ey,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ez,List.mem_append] at hv
    all_goals rcases hv with hv|hv
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
  · intro u v hu hv
    simp only [ea,List.mem_append] at hv
    rcases hv with hv|hv
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
  · intro u v hu hv
    simp only [ey,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [eb,List.mem_append] at hv
    all_goals rcases hv with hv|hv
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
  · intro u v hu hv
    simp only [ez,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ec,List.mem_append] at hv
    all_goals rcases hv with (hv|hv)|hv
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩

set_option maxHeartbeats 1000000 in
theorem placeII (k : Nat) (X Y Z A B C : List α)
    (w : AmountsII k X.length Y.length Z.length A.length B.length C.length) :
    Slices 5 (budget k) X Y Z A B C := by
  obtain ⟨x1,x2,y1,y2,z1,z2,c1,c2,
    lx,ly,lz,lc,t0,t1,t2,t3,t4⟩ := w
  obtain ⟨X1,X2,hx1,hx2,ex⟩ :=
    pieces2 X x1 x2 lx
  obtain ⟨Y1,Y2,hy1,hy2,ey⟩ :=
    pieces2 Y y1 y2 ly
  obtain ⟨Z1,Z2,hz1,hz2,ez⟩ :=
    pieces2 Z z1 z2 lz
  obtain ⟨C1,C2,hc1,hc2,ec⟩ :=
    pieces2 C c1 c2 lc
  let L0 := X1 ++ Y1 ++ Y2 ++ B
  let L1 := Z1 ++ Z2 ++ C1
  let L2 := X1 ++ Y2 ++ Z1
  let L3 := X2 ++ Y1 ++ Z1 ++ Z2 ++ C2
  let L4 := X1 ++ X2 ++ Y2 ++ Z2 ++ A
  refine ⟨[L0,L1,L2,L3,L4],by simp,?_,?_,?_,?_,?_,?_,?_⟩
  · intro S hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · simpa only [L0,List.length_append,hx1,hy1,hy2] using t0
    · simpa only [L1,List.length_append,hz1,hz2,hc1] using t1
    · simpa only [L2,List.length_append,hx1,hy2,hz1] using t2
    · simpa only [L3,List.length_append,hx2,hy1,hz1,hz2,hc2] using t3
    · simpa only [L4,List.length_append,hx1,hx2,hy2,hz2] using t4
  · intro u v hu hv
    simp only [ex,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ey,List.mem_append] at hv
    all_goals rcases hv with hv|hv
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
  · intro u v hu hv
    simp only [ex,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ez,List.mem_append] at hv
    all_goals rcases hv with hv|hv
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
  · intro u v hu hv
    simp only [ey,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ez,List.mem_append] at hv
    all_goals rcases hv with hv|hv
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
  · intro u v hu hv
    simp only [ex,List.mem_append] at hu
    rcases hu with hu|hu
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
  · intro u v hu hv
    simp only [ey,List.mem_append] at hu
    rcases hu with hu|hu
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
  · intro u v hu hv
    simp only [ez,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ec,List.mem_append] at hv
    all_goals rcases hv with hv|hv
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩

theorem tables (k : Nat) :
    Certificates 5 (budget k) k (fun x y z => bad8 k (43*x) (43*y) (43*z)) := by
  intro α X Y Z A B C qa qb qc xy yz bad
  rcases bad with reg|reg
  · exact placeI _ _ _ _ _ _ _ (amountsI _ _ _ _ _ _ _ qa qb qc xy yz reg)
  · exact placeII _ _ _ _ _ _ _ (amountsII _ _ _ _ _ _ _ qa qb qc xy yz reg)

end Eight
