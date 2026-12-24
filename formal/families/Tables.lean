import Bins
import SixBins

namespace Nine
open LocalPairs

variable {α : Type} {k : Nat} {A B D : List α}

theorem Together.flip {bins : List (List α)} (t : Together bins A B) : Together bins B A := by
  intro x y hx hy
  obtain ⟨S,hs,hy,hx⟩ := t y x hy hx
  exact ⟨S,hs,hx,hy⟩

private def Fits (k : Nat) (A B D : List α) : Prop :=
  ∃ bins : List (List α), bins.length ≤ 6 ∧
    (∀ S, S ∈ bins → S.length ≤ budget k) ∧ Traps [A,B,D] bins

private theorem reorder {P Q R : List α} (sub : [P,Q,R] ⊆ [A,B,D]) (h : Fits k P Q R) :
    Fits k A B D := by
  obtain ⟨bins,n,small,t⟩ := h
  exact ⟨bins,n,small,fun x y hit => t x y (fun E he => hit E (sub he))⟩

variable [DecidableEq α]

def lone (A B D : List α) := diff (diff A B) D

theorem mem_lone {x : α} : x ∈ lone A B D ↔ (x ∈ A ∧ x ∉ B) ∧ x ∉ D := by
  simp only [lone, mem_diff]

theorem lone_count (ha : A.Nodup) (h : Empty3 A B D) :
    (lone A B D).length + ov A B + ov A D = A.length := by
  have eq : ov (diff A B) D = ov A D := by
    apply Nat.le_antisymm
    · apply (clean_both (clean_diff ha B) D).length_le_of_subset
      intro x hx
      obtain ⟨e,d⟩ := mem_both.mp hx
      exact mem_both.mpr ⟨(mem_diff.mp e).1,d⟩
    · apply (clean_both ha D).length_le_of_subset
      intro x hx
      obtain ⟨a,d⟩ := mem_both.mp hx
      exact mem_both.mpr ⟨mem_diff.mpr ⟨a, fun b => h x a b d⟩,d⟩
  have h1 := partition A B
  have h2 := partition (diff A B) D
  unfold lone
  omega

private theorem fits_of_loaded (empty : Empty3 A B D)
    (loaded : Loaded k (both A B) (both A D) (both B D)
      (lone D A B) (lone B A D) (lone A B D)) : Fits k A B D := by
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

private theorem ordered (na : A.Nodup) (nb : B.Nodup) (nd : D.Nodup)
    (la : A.length = k) (lb : B.length = k) (ld : D.length = k)
    (empty : Empty3 A B D)
    (xy : 46 * ov A B ≤ 46 * ov A D) (yz : 46 * ov A D ≤ 46 * ov B D)
    (bad : bad9 k (46 * ov A B) (46 * ov A D) (46 * ov B D)) : Fits k A B D := by
  have qa := lone_count (B:=A) (D:=B) nd (fun t w u v => empty t u v w)
  have qb := lone_count (B:=A) (D:=D) nb (fun t v u w => empty t u v w)
  have qc := lone_count na empty
  rw [ov_comm nd na, ov_comm nd nb, ld] at qa
  rw [ov_comm nb na, lb] at qb
  rw [la] at qc
  have first : ov A B ≤ ov A D := by omega
  have second : ov A D ≤ ov B D := by omega
  apply fits_of_loaded empty
  rcases bad with ⟨left,right⟩|⟨left,right,line⟩
  · exact placeI _ _ _ _ _ _ _
      (weightsI _ _ _ _ _ _ _ qa qb qc first second left right)
  apply placeII
  by_cases side : 92 * ov A D ≤ 46 * ov B D + 13*k
  · exact weightsIIa _ _ _ _ _ _ _ qa qb qc first second left right side
  · exact weightsIIb _ _ _ _ _ _ _ qa qb qc first second left right (by unfold ov at line; omega) (by unfold ov at side; omega)

theorem six_bins (α : Type) [DecidableEq α] (k : Nat) : SixBins α k := by
  intro A B D na nb nd la lb ld empty x y z order bad
  have ab := ov_comm nb na
  have ad := ov_comm nd na
  have bd := ov_comm nd nb
  obtain ⟨xy,yz,order⟩ := order
  change Fits k A B D
  rcases order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ordered na nb nd la lb ld empty xy yz bad
  · apply reorder (P:=B) (Q:=A) (R:=D) (by intro t h; simp at h ⊢; grind)
    apply ordered nb na nd lb la ld (fun t v u w => empty t u v w)
    · rw [ab]; exact xy
    · exact yz
    · rw [ab]; exact bad
  · apply reorder (P:=A) (Q:=D) (R:=B) (by intro t h; simp at h ⊢; grind)
    apply ordered na nd nb la ld lb (fun t u w v => empty t u v w)
    · exact xy
    · rw [bd]; exact yz
    · rw [bd]; exact bad
  · apply reorder (P:=B) (Q:=D) (R:=A) (by intro t h; simp at h ⊢; grind)
    apply ordered nb nd na lb ld la (fun t v w u => empty t u v w)
    · rw [ab]; exact xy
    · rw [ab,ad]; exact yz
    · rw [ab,ad]; exact bad
  · apply reorder (P:=D) (Q:=A) (R:=B) (by intro t h; simp at h ⊢; grind)
    apply ordered nd na nb ld la lb (fun t w u v => empty t u v w)
    · rw [ad,bd]; exact xy
    · rw [bd]; exact yz
    · rw [ad,bd]; exact bad
  · apply reorder (P:=D) (Q:=B) (R:=A) (by intro t h; simp at h ⊢; grind)
    apply ordered nd nb na ld lb la (fun t w v u => empty t u v w)
    · rw [bd,ad]; exact xy
    · rw [ad,ab]; exact yz
    · rw [bd,ad,ab]; exact bad

end Nine
