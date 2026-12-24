import Loads

/-! From integer amounts to actual bins. Every displayed bin is a concatenation
of slices. A separate membership proof checks each relevant pair of slices. -/
namespace Nine
variable {α : Type}

def Together (bins : List (List α)) (A B : List α) : Prop :=
  ∀ x y, x ∈ A → y ∈ B → ∃ S, S ∈ bins ∧ x ∈ S ∧ y ∈ S

def Loaded (k : Nat) (X Y Z A B C : List α) : Prop :=
  ∃ bins : List (List α), bins.length ≤ 6 ∧ (∀ S, S ∈ bins → S.length ≤ budget k) ∧
    Together bins X Y ∧ Together bins X Z ∧ Together bins Y Z ∧
    Together bins X A ∧ Together bins Y B ∧ Together bins Z C

private theorem pieces2 (E : List α) (a b : Nat)
    (h : a+b = E.length) :
    ∃ A B : List α,
      A.length = a ∧ B.length = b ∧
      E = A ++ B := by
  exact ⟨E.take a, E.drop a, List.length_take_of_le (by omega),
    by rw [List.length_drop]; omega, (List.take_append_drop a E).symm⟩

private theorem pieces3 (E : List α) (a b c : Nat)
    (h : a+b+c = E.length) :
    ∃ A B C : List α,
      A.length = a ∧ B.length = b ∧ C.length = c ∧
      E = A ++ B ++ C := by
  obtain ⟨T,C,ht,hc,eq⟩ := pieces2 E (a+b) c h
  obtain ⟨A,B,ha,hb,et⟩ := pieces2 T a b ht.symm
  exact ⟨A,B,C,ha,hb,hc,by rw [eq,et]⟩

private theorem pieces4 (E : List α) (a b c d : Nat)
    (h : a+b+c+d = E.length) :
    ∃ A B C D : List α,
      A.length = a ∧ B.length = b ∧ C.length = c ∧ D.length = d ∧
      E = A ++ B ++ C ++ D := by
  obtain ⟨T,D,ht,hd,eq⟩ := pieces2 E (a+b+c) d h
  obtain ⟨A,B,C,ha,hb,hc,et⟩ := pieces3 T a b c ht.symm
  exact ⟨A,B,C,D,ha,hb,hc,hd,by rw [eq,et]⟩

private theorem pieces5 (S : List α) (a b c d e : Nat)
    (h : a+b+c+d+e = S.length) :
    ∃ A B C D E : List α,
      A.length = a ∧ B.length = b ∧ C.length = c ∧ D.length = d ∧ E.length = e ∧
      S = A ++ B ++ C ++ D ++ E := by
  obtain ⟨T,E,ht,he,eq⟩ := pieces2 S (a+b+c+d) e h
  obtain ⟨A,B,C,D,ha,hb,hc,hd,et⟩ := pieces4 T a b c d ht.symm
  exact ⟨A,B,C,D,E,ha,hb,hc,hd,he,by rw [eq,et]⟩

set_option maxHeartbeats 600000 in
theorem placeI (k : Nat) (X Y Z A B C : List α)
    (w : ∃ z1 z2 a1 a2 a3 b1 b2 b3 c1 c2 c3 c4 c5 : Nat,
      z1 + z2 = Z.length ∧
      a1 + a2 + a3 = A.length ∧
      b1 + b2 + b3 = B.length ∧
      c1 + c2 + c3 + c4 + c5 = C.length ∧
      z2 + c1 + c2 ≤ budget k ∧
      X.length + z1 + a1 + c2 + c3 + c4 ≤ budget k ∧
      Y.length + z2 + b1 + c4 + c5 ≤ budget k ∧
      Y.length + z1 + b3 + c1 + c5 ≤ budget k ∧
      X.length + Y.length + a2 + b2 ≤ budget k ∧
      X.length + z2 + a3 + c3 ≤ budget k) :
    Loaded k X Y Z A B C := by
  obtain ⟨z1,z2,a1,a2,a3,b1,b2,b3,c1,c2,c3,c4,c5,
    lz,la,lb,lc,t0,t1,t2,t3,t4,t5⟩ := w
  obtain ⟨Z1,Z2,hz1,hz2,ez⟩ :=
    pieces2 Z z1 z2 lz
  obtain ⟨A1,A2,A3,ha1,ha2,ha3,ea⟩ :=
    pieces3 A a1 a2 a3 la
  obtain ⟨B1,B2,B3,hb1,hb2,hb3,eb⟩ :=
    pieces3 B b1 b2 b3 lb
  obtain ⟨C1,C2,C3,C4,C5,hc1,hc2,hc3,hc4,hc5,ec⟩ :=
    pieces5 C c1 c2 c3 c4 c5 lc
  let L0 := Z2 ++ C1 ++ C2
  let L1 := X ++ Z1 ++ A1 ++ C2 ++ C3 ++ C4
  let L2 := Y ++ Z2 ++ B1 ++ C4 ++ C5
  let L3 := Y ++ Z1 ++ B3 ++ C1 ++ C5
  let L4 := X ++ Y ++ A2 ++ B2
  let L5 := X ++ Z2 ++ A3 ++ C3
  refine ⟨[L0,L1,L2,L3,L4,L5],by simp,?_,?_,?_,?_,?_,?_,?_⟩
  · intro S hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · simpa only [L0,List.length_append,hz2,hc1,hc2] using t0
    · simpa only [L1,List.length_append,hz1,ha1,hc2,hc3,hc4] using t1
    · simpa only [L2,List.length_append,hz2,hb1,hc4,hc5] using t2
    · simpa only [L3,List.length_append,hz1,hb3,hc1,hc5] using t3
    · simpa only [L4,List.length_append,ha2,hb2] using t4
    · simpa only [L5,List.length_append,hz2,ha3,hc3] using t5
  · intro u v hu hv
    exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
  · intro u v hu hv
    simp only [ez,List.mem_append] at hv
    rcases hv with hv|hv
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩
  · intro u v hu hv
    simp only [ez,List.mem_append] at hv
    rcases hv with hv|hv
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
  · intro u v hu hv
    simp only [ea,List.mem_append] at hv
    rcases hv with (hv|hv)|hv
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩
  · intro u v hu hv
    simp only [eb,List.mem_append] at hv
    rcases hv with (hv|hv)|hv
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
  · intro u v hu hv
    simp only [ez,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ec,List.mem_append] at hv
    all_goals rcases hv with (((hv|hv)|hv)|hv)|hv
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩

set_option maxHeartbeats 600000 in
theorem placeII (k : Nat) (X Y Z A B C : List α)
    (w : ∃ x1 x2 y1 y2 z1 z2 z3 b1 b2 c1 c2 c3 : Nat,
      x1 + x2 = X.length ∧
      y1 + y2 = Y.length ∧
      z1 + z2 + z3 = Z.length ∧
      b1 + b2 = B.length ∧
      c1 + c2 + c3 = C.length ∧
      x1 + x2 + z1 + A.length + c1 ≤ budget k ∧
      x1 + x2 + z2 + z3 + c1 ≤ budget k ∧
      x1 + y1 + y2 + b1 ≤ budget k ∧
      y1 + z1 + z2 + c3 ≤ budget k ∧
      y2 + z1 + z2 + z3 + c2 ≤ budget k ∧
      x2 + y1 + y2 + z3 + b2 + c3 ≤ budget k) :
    Loaded k X Y Z A B C := by
  obtain ⟨x1,x2,y1,y2,z1,z2,z3,b1,b2,c1,c2,c3,
    lx,ly,lz,lb,lc,t0,t1,t2,t3,t4,t5⟩ := w
  obtain ⟨X1,X2,hx1,hx2,ex⟩ :=
    pieces2 X x1 x2 lx
  obtain ⟨Y1,Y2,hy1,hy2,ey⟩ :=
    pieces2 Y y1 y2 ly
  obtain ⟨Z1,Z2,Z3,hz1,hz2,hz3,ez⟩ :=
    pieces3 Z z1 z2 z3 lz
  obtain ⟨B1,B2,hb1,hb2,eb⟩ :=
    pieces2 B b1 b2 lb
  obtain ⟨C1,C2,C3,hc1,hc2,hc3,ec⟩ :=
    pieces3 C c1 c2 c3 lc
  let L0 := X1 ++ X2 ++ Z1 ++ A ++ C1
  let L1 := X1 ++ X2 ++ Z2 ++ Z3 ++ C1
  let L2 := X1 ++ Y1 ++ Y2 ++ B1
  let L3 := Y1 ++ Z1 ++ Z2 ++ C3
  let L4 := Y2 ++ Z1 ++ Z2 ++ Z3 ++ C2
  let L5 := X2 ++ Y1 ++ Y2 ++ Z3 ++ B2 ++ C3
  refine ⟨[L0,L1,L2,L3,L4,L5],by simp,?_,?_,?_,?_,?_,?_,?_⟩
  · intro S hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · simpa only [L0,List.length_append,hx1,hx2,hz1,hc1] using t0
    · simpa only [L1,List.length_append,hx1,hx2,hz2,hz3,hc1] using t1
    · simpa only [L2,List.length_append,hx1,hy1,hy2,hb1] using t2
    · simpa only [L3,List.length_append,hy1,hz1,hz2,hc3] using t3
    · simpa only [L4,List.length_append,hy2,hz1,hz2,hz3,hc2] using t4
    · simpa only [L5,List.length_append,hx2,hy1,hy2,hz3,hb2,hc3] using t5
  · intro u v hu hv
    simp only [ex,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ey,List.mem_append] at hv
    all_goals rcases hv with hv|hv
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩
  · intro u v hu hv
    simp only [ex,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ez,List.mem_append] at hv
    all_goals rcases hv with (hv|hv)|hv
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
  · intro u v hu hv
    simp only [ey,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [ez,List.mem_append] at hv
    all_goals rcases hv with (hv|hv)|hv
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
  · intro u v hu hv
    simp only [ex,List.mem_append] at hu
    rcases hu with hu|hu
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
  · intro u v hu hv
    simp only [ey,List.mem_append] at hu
    rcases hu with hu|hu
    all_goals simp only [eb,List.mem_append] at hv
    all_goals rcases hv with hv|hv
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩
    · exact ⟨L2, by simp, by simp [L2,hu], by simp [L2,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩
  · intro u v hu hv
    simp only [ez,List.mem_append] at hu
    rcases hu with (hu|hu)|hu
    all_goals simp only [ec,List.mem_append] at hv
    all_goals rcases hv with (hv|hv)|hv
    · exact ⟨L0, by simp, by simp [L0,hu], by simp [L0,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L3, by simp, by simp [L3,hu], by simp [L3,hv]⟩
    · exact ⟨L1, by simp, by simp [L1,hu], by simp [L1,hv]⟩
    · exact ⟨L4, by simp, by simp [L4,hu], by simp [L4,hv]⟩
    · exact ⟨L5, by simp, by simp [L5,hu], by simp [L5,hv]⟩

end Nine
