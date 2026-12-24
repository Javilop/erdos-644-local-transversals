import Family

/-! Common three-edge incidence argument for the five- and seven-bin tables. -/
namespace LocalCover
open Nine LocalPairs
variable {α : Type} {k r t : Nat} {A B D : List α}

def Slices (r t : Nat) (X Y Z A B C : List α) : Prop :=
  ∃ bins : List (List α), bins.length ≤ r ∧ (∀ S, S ∈ bins → S.length ≤ t) ∧
    Together bins X Y ∧ Together bins X Z ∧ Together bins Y Z ∧
    Together bins X A ∧ Together bins Y B ∧ Together bins Z C

def Certificates (r t k : Nat) (bad : Nat → Nat → Nat → Prop) : Prop :=
  ∀ {α : Type} (X Y Z A B C : List α),
    A.length + Y.length + Z.length = k → B.length + X.length + Z.length = k →
    C.length + X.length + Y.length = k → X.length ≤ Y.length → Y.length ≤ Z.length →
    bad X.length Y.length Z.length → Slices r t X Y Z A B C

variable {bad : Nat → Nat → Nat → Prop}

private def Fits (r t : Nat) (A B D : List α) : Prop :=
  ∃ bins : List (List α), bins.length ≤ r ∧
    (∀ S, S ∈ bins → S.length ≤ t) ∧ Traps [A,B,D] bins

private theorem reorder {P Q R : List α} (sub : [P,Q,R] ⊆ [A,B,D]) (h : Fits r t P Q R) :
    Fits r t A B D := by
  obtain ⟨bins,n,small,t⟩ := h
  exact ⟨bins,n,small,fun x y hit => t x y (fun E he => hit E (sub he))⟩

variable [DecidableEq α]

private theorem fits_of_loaded (empty : Empty3 A B D)
    (loaded : Slices r t (both A B) (both A D) (both B D)
      (lone D A B) (lone B A D) (lone A B D)) : Fits r t A B D := by
  obtain ⟨bins,num,small,xy,xz,yz,xa,yb,zc⟩ := loaded
  let joint := fun u v => ∃ S, S ∈ bins ∧ u ∈ S ∧ v ∈ S
  have rev {u v} (h : joint u v) : joint v u := by
    obtain ⟨S,hs,hu,hv⟩ := h
    exact ⟨S,hs,hv,hu⟩
  have left (u v) (a : u ∈ A) (b : u ∈ B) (d : v ∈ D) : joint u v := by
    have e := mem_both.mpr ⟨a,b⟩
    by_cases av : v ∈ A
    · exact xy u v e (mem_both.mpr ⟨av,d⟩)
    by_cases bv : v ∈ B
    · exact xz u v e (mem_both.mpr ⟨bv,d⟩)
    exact xa u v e (mem_lone.mpr ⟨⟨d,av⟩,bv⟩)
  have mid (u v) (a : u ∈ A) (d : u ∈ D) (b : v ∈ B) : joint u v := by
    have e := mem_both.mpr ⟨a,d⟩
    by_cases av : v ∈ A
    · exact xy.flip u v e (mem_both.mpr ⟨av,b⟩)
    by_cases dv : v ∈ D
    · exact yz u v e (mem_both.mpr ⟨b,dv⟩)
    exact yb u v e (mem_lone.mpr ⟨⟨b,av⟩,dv⟩)
  have right (u v) (b : u ∈ B) (d : u ∈ D) (a : v ∈ A) : joint u v := by
    have e := mem_both.mpr ⟨b,d⟩
    by_cases bv : v ∈ B
    · exact xz.flip u v e (mem_both.mpr ⟨a,bv⟩)
    by_cases dv : v ∈ D
    · exact yz.flip u v e (mem_both.mpr ⟨a,dv⟩)
    exact zc u v e (mem_lone.mpr ⟨⟨a,bv⟩,dv⟩)
  refine ⟨bins,num,small,?_⟩
  intro u v hit
  rcases hit A (by simp) with a|a <;> rcases hit B (by simp) with b|b <;>
    rcases hit D (by simp) with d|d
  · exact False.elim (empty u a b d)
  · exact left u v a b d
  · exact mid u v a d b
  · exact rev (right v u b d a)
  · exact right u v b d a
  · exact rev (mid v u a d b)
  · exact rev (left v u a b d)
  · exact False.elim (empty v a b d)

private theorem ordered (cert : Certificates r t k bad)
    (na : A.Nodup) (nb : B.Nodup) (nd : D.Nodup)
    (la : A.length = k) (lb : B.length = k) (ld : D.length = k)
    (empty : Empty3 A B D)
    (xy : ov A B ≤ ov A D) (yz : ov A D ≤ ov B D)
    (excluded : bad (ov A B) (ov A D) (ov B D)) : Fits r t A B D := by
  have qa := lone_count (B:=A) (D:=B) nd (fun t w u v => empty t u v w)
  have qb := lone_count (B:=A) (D:=D) nb (fun t v u w => empty t u v w)
  have qc := lone_count na empty
  rw [ov_comm nd na, ov_comm nd nb, ld] at qa
  rw [ov_comm nb na, lb] at qb
  rw [la] at qc
  exact fits_of_loaded empty (cert _ _ _ _ _ _ qa qb qc xy yz excluded)

theorem trapped_triple (cert : Certificates r t k bad)
    (na : A.Nodup) (nb : B.Nodup) (nd : D.Nodup)
    (la : A.length = k) (lb : B.length = k) (ld : D.length = k)
    (empty : Empty3 A B D) {x y z : Nat}
    (order : Sorts (ov A B) (ov A D) (ov B D) x y z) (excluded : bad x y z) :
    ∃ bins : List (List α), bins.length ≤ r ∧
      (∀ S, S ∈ bins → S.length ≤ t) ∧ Traps [A,B,D] bins := by
  have ab := ov_comm nb na
  have ad := ov_comm nd na
  have bd := ov_comm nd nb
  obtain ⟨xy,yz,order⟩ := order
  change Fits r t A B D
  rcases order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ordered cert na nb nd la lb ld empty xy yz excluded
  · apply reorder (P:=B) (Q:=A) (R:=D) (by intro t h; simp at h ⊢; grind)
    apply ordered cert nb na nd lb la ld (fun t v u w => empty t u v w)
    · rw [ab]; exact xy
    · exact yz
    · rw [ab]; exact excluded
  · apply reorder (P:=A) (Q:=D) (R:=B) (by intro t h; simp at h ⊢; grind)
    apply ordered cert na nd nb la ld lb (fun t u w v => empty t u v w)
    · exact xy
    · rw [bd]; exact yz
    · rw [bd]; exact excluded
  · apply reorder (P:=B) (Q:=D) (R:=A) (by intro t h; simp at h ⊢; grind)
    apply ordered cert nb nd na lb ld la (fun t v w u => empty t u v w)
    · rw [ab]; exact xy
    · rw [ab,ad]; exact yz
    · rw [ab,ad]; exact excluded
  · apply reorder (P:=D) (Q:=A) (R:=B) (by intro t h; simp at h ⊢; grind)
    apply ordered cert nd na nb ld la lb (fun t w u v => empty t u v w)
    · rw [ad,bd]; exact xy
    · rw [bd]; exact yz
    · rw [ad,bd]; exact excluded
  · apply reorder (P:=D) (Q:=B) (R:=A) (by intro t h; simp at h ⊢; grind)
    apply ordered cert nd nb na ld lb la (fun t w v u => empty t u v w)
    · rw [bd,ad]; exact xy
    · rw [ad,ab]; exact yz
    · rw [bd,ad,ab]; exact excluded

end LocalCover
