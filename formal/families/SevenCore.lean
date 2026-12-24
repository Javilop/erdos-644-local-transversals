import MinSet
import Parts
import Seven

/-! For seven edges we work in point counts. Every normalized comparison is
cleared by multiplying by 87. -/
namespace Seven
open LocalCover Nine

variable {α : Type} {H : List α → Prop} {k : Nat}
variable {A B C E F G S T : List α}

def target (k : Nat) := (73*k+86)/87 + 1

structure Counter (H : List α → Prop) (k : Nat) : Prop where
  pos : 0 < k
  unif : Uniform H k
  loc : Local 7 H
  av : Avoid H (target k)

structure Tri (H : List α → Prop) (B C E : List α) : Prop where
  bh : H B
  ch : H C
  eh : H E
  empty : Empty3 B C E

theorem Tri.bc (g : Tri H B C E) : Tri H C B E :=
  ⟨g.ch,g.bh,g.eh,fun x c b e => g.empty x b c e⟩

theorem Tri.ce (g : Tri H B C E) : Tri H B E C :=
  ⟨g.bh,g.eh,g.ch,fun x b e c => g.empty x b c e⟩

theorem Tri.be (g : Tri H B C E) : Tri H E C B :=
  ⟨g.eh,g.ch,g.bh,fun x e c b => g.empty x b c e⟩

theorem Counter.clean (ct : Counter H k) (h : H A) : A.Nodup := (ct.unif _ h).1

theorem Counter.len (ct : Counter H k) (h : H A) : A.length = k := (ct.unif _ h).2

theorem Counter.avoid (ct : Counter H k) (S : List α) (h : 87*S.length < 73*k+174) :
    ∃ G, H G ∧ Apart S G :=
  ct.av S (by unfold target; omega)

theorem left_apart (h : Apart (S ++ T) G) : Apart S G :=
  fun _ x => h _ (List.mem_append.mpr (.inl x))

theorem right_apart (h : Apart (S ++ T) G) : Apart T G :=
  fun _ x => h _ (List.mem_append.mpr (.inr x))

def Joint (L : List (List α)) (x y : α) := ∃ S, S ∈ L ∧ x ∈ S ∧ y ∈ S

theorem Joint.symm {L : List (List α)} {x y : α} (e : Joint L x y) : Joint L y x := by
  obtain ⟨S,h,a,b⟩ := e
  exact ⟨S,h,b,a⟩

theorem block3 (ct : Counter H k) (g : Tri H B C E)
    (L M N O : List α) (l : L.length ≤ target k) (m : M.length ≤ target k)
    (n : N.length ≤ target k) (o : O.length ≤ target k)
    (trap : ∀ x y, PairHits x y B → PairHits x y C → PairHits x y E →
      Joint [L,M,N,O] x y) : False := by
  apply LocalCover.no_bin_cover ct.loc ct.av [B,C,E] [L,M,N,O] (by simp) (by simp)
  · simp [g.bh,g.ch,g.eh]
  · simp [l,m,n,o]
  · exact fun x y h => trap x y (h B (by simp)) (h C (by simp)) (h E (by simp))

theorem block4 (ct : Counter H k) (g : Tri H B C E) (hf : H F)
    (L M N : List α) (l : L.length ≤ target k) (m : M.length ≤ target k)
    (n : N.length ≤ target k)
    (trap : ∀ x y, PairHits x y B → PairHits x y C → PairHits x y E →
      PairHits x y F → Joint [L,M,N] x y) : False := by
  apply LocalCover.no_bin_cover ct.loc ct.av [B,C,E,F] [L,M,N] (by simp) (by simp)
  · simp [g.bh,g.ch,g.eh,hf]
  · simp [l,m,n]
  · exact fun x y h => trap x y (h B (by simp)) (h C (by simp)) (h E (by simp)) (h F (by simp))

theorem block5 (ct : Counter H k) (g : Tri H B C E) (hf : H F) (hg : H G)
    (L M : List α) (l : L.length ≤ target k) (m : M.length ≤ target k)
    (trap : ∀ x y, PairHits x y B → PairHits x y C → PairHits x y E →
      PairHits x y F → PairHits x y G → Joint [L,M] x y) : False := by
  apply LocalCover.no_bin_cover ct.loc ct.av [B,C,E,F,G] [L,M] (by simp) (by simp)
  · simp [g.bh,g.ch,g.eh,hf,hg]
  · simp [l,m]
  · exact fun x y h => trap x y (h B (by simp)) (h C (by simp)) (h E (by simp))
      (h F (by simp)) (h G (by simp))

theorem split_test {S T U : List α} (eq : S = T ++ U) (x : α) :
    x ∈ S → x ∈ T ∨ x ∈ U := by
  rw [eq]; exact List.mem_append.mp

theorem split_at (S : List α) (n : Nat) (x : α) :
    x ∈ S → x ∈ S.take n ∨ x ∈ S.drop n :=
  split_test (List.take_append_drop n S).symm x

theorem eq_count (a : A.Nodup) (b : B.Nodup) (h : ∀ x, x ∈ A ↔ x ∈ B) :
    A.length = B.length :=
  Nat.le_antisymm (a.length_le_of_subset fun _ ha => (h _).mp ha)
    (b.length_le_of_subset fun _ hb => (h _).mpr hb)

variable [DecidableEq α]

theorem clean_lone (na : A.Nodup) (B C : List α) : (lone A B C).Nodup :=
  clean_diff (clean_diff na B) C

theorem zero_trace (miss : Apart A B) : ov A B = 0 := by
  unfold ov
  cases h : both A B with
  | nil => rfl
  | cons x L =>
    have e : x ∈ both A B := by rw [h]; simp
    exact False.elim (miss x (mem_both.mp e).1 (mem_both.mp e).2)

theorem trace_flip (na : A.Nodup) (nb : B.Nodup) (T : List α) :
    ov (both A B) T = ov (both B A) T := by
  apply eq_count (clean_both (clean_both na _) _) (clean_both (clean_both nb _) _)
  intro x
  simp only [mem_both]
  grind

theorem trace_eq (na : A.Nodup) (nb : B.Nodup) (S T : List α)
    (eq : ∀ x, (x ∈ A ∧ x ∈ S) ↔ (x ∈ B ∧ x ∈ T)) : ov A S = ov B T := by
  apply eq_count (clean_both na _) (clean_both nb _)
  intro x
  simpa only [mem_both] using eq x

theorem tri_of_miss (ha : H A) (hb : H B) (hg : H G) (miss : Apart (both A B) G) :
    Tri H A B G :=
  ⟨ha,hb,hg,fun x a b => miss x (mem_both.mpr ⟨a,b⟩)⟩

theorem traces (na : A.Nodup) (empty : Empty3 A B C) (G : List α) :
    ov A G = ov (both A B) G + ov (both A C) G + ov (lone A B C) G := by
  have n := clean_both na G
  have t := lone_count (B:=B) (D:=C) n (fun x a => empty x (mem_both.mp a).1)
  have f (D : List α) : ov (both A G) D = ov (both A D) G := by
    apply trace_eq n (clean_both na _)
    intro x
    simp only [mem_both]
    grind
  have r : (lone (both A G) B C).length = ov (lone A B C) G := by
    apply eq_count (clean_lone n _ _) (clean_both (clean_lone na _ _) _)
    intro x
    simp only [mem_lone,mem_both]
    grind
  rw [f B, f C, r] at t
  change _ = ov A G at t
  omega

theorem lengths (ct : Counter H k) (g : Tri H B C E) :
    (lone B C E).length + ov B C + ov B E = k ∧
    (lone C B E).length + ov B C + ov C E = k ∧
    (lone E B C).length + ov B E + ov C E = k := by
  have b := ct.clean g.bh
  have c := ct.clean g.ch
  have e := ct.clean g.eh
  have ib := lone_count b g.empty
  have ic := lone_count c g.bc.empty
  have ie := lone_count e g.ce.bc.empty
  rw [ct.len g.bh] at ib
  rw [ov_comm c b,ct.len g.ch] at ic
  rw [ov_comm e b,ov_comm e c,ct.len g.eh] at ie
  exact ⟨ib,ic,ie⟩

theorem contacts (ct : Counter H k) (g : Tri H B C E) (G : List α) :
    ov B G = ov (both B C) G + ov (both B E) G + ov (lone B C E) G ∧
    ov C G = ov (both B C) G + ov (both C E) G + ov (lone C B E) G ∧
    ov E G = ov (both B E) G + ov (both C E) G + ov (lone E B C) G := by
  have b := ct.clean g.bh
  have c := ct.clean g.ch
  have e := ct.clean g.eh
  have tc := traces c g.bc.empty G
  have te := traces e g.ce.bc.empty G
  rw [trace_flip c b] at tc
  rw [trace_flip e b,trace_flip e c] at te
  exact ⟨traces b g.empty G,tc,te⟩

def exterior (G B C E : List α) := diff (lone G B C) E

theorem private_count (ct : Counter H k) (g : Tri H B C E) (hg : H G)
    (miss : Apart (both B C) G) :
    ov B G + ov C G + ov (lone E B C) G + (exterior G B C E).length = k := by
  have n := ct.clean hg
  have e := ct.clean g.eh
  have r := lone_count (B:=B) (D:=C) n
    (fun x a b c => miss x (mem_both.mpr ⟨b,c⟩) a)
  have q := partition (lone G B C) E
  have t : ov (lone G B C) E = ov (lone E B C) G := by
    apply trace_eq (clean_lone n _ _) (clean_lone e _ _)
    intro x
    simp only [mem_lone]
    grind
  rw [ov_comm n (ct.clean g.bh),ov_comm n (ct.clean g.ch),ct.len hg] at r
  rw [t] at q
  unfold exterior
  omega

theorem extend (a : A.Nodup) (sub : S ⊆ A) (n : Nat) (lo : S.length ≤ n)
    (hi : n ≤ A.length) :
    ∃ T : List α, T.Nodup ∧ S ⊆ T ∧ T ⊆ A ∧ T.length = n := by
  obtain ⟨M,nm,len,mem⟩ := Nine.clean S
  have ms : M ⊆ A := fun _ h => sub ((mem _).mp h)
  let t := n - M.length
  have fit : t ≤ (diff A M).length := by
    have e := partition A M
    rw [ov_of_sub a nm ms] at e
    unfold t
    omega
  refine ⟨M ++ (diff A M).take t,?_,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨nm,clean_take (clean_diff a M) t,?_⟩
    rintro x h _ e rfl
    exact (mem_diff.mp (List.mem_of_mem_take e)).2 h
  · exact fun x h => List.mem_append.mpr (.inl ((mem x).mpr h))
  · intro x h
    rcases List.mem_append.mp h with h|h
    · exact ms h
    exact (mem_diff.mp (List.mem_of_mem_take h)).1
  · rw [List.length_append,List.length_take_of_le fit]
    unfold t
    omega

end Seven
