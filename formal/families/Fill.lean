import Family

/-! Distribute a list among spare capacities, preserving prior contents. -/
namespace LocalCover
open Nine
variable {α : Type}

def mass (L : List (List α)) : Nat := (L.map List.length).sum

@[simp] theorem mass_cons (S : List α) (L : List (List α)) :
    mass (S::L) = S.length + mass L := by simp [mass]

@[simp] theorem mass_nil : mass ([] : List (List α)) = 0 := rfl

theorem mass_append (L M : List (List α)) : mass (L ++ M) = mass L + mass M := by
  simp [mass]

def FitsAll (L : List (List α)) (t : Nat) := ∀ S, S ∈ L → S.length ≤ t

def Spans (L : List (List α)) (R : List α) := ∀ x, x ∈ R → ∃ S, S ∈ L ∧ x ∈ S

def Includes (L : List (List α)) (W : List α) := ∀ S, S ∈ L → W ⊆ S

def Extends (L M : List (List α)) := ∀ S, S ∈ L → ∃ T, T ∈ M ∧ S ⊆ T

theorem fill {L : List (List α)} {R W : List α} {t : Nat}
    (sizes : FitsAll L t) (all : Includes L W)
    (room : mass L + R.length ≤ L.length * t) :
    ∃ M, M.length = L.length ∧ FitsAll M t ∧ Includes M W ∧ Extends L M ∧ Spans M R := by
  induction L generalizing R with
  | nil =>
    have e : R = [] := by apply List.eq_nil_of_length_eq_zero; simpa using room
    exact ⟨[],by simp [e,FitsAll,Includes,Extends,Spans]⟩
  | cons S L ih =>
    let n := t - S.length
    let T := S ++ R.take n
    have le := sizes S (by simp)
    have room' : mass L + (R.drop n).length ≤ L.length * t := by
      rw [mass_cons,List.length_cons,Nat.succ_mul] at room
      rw [List.length_drop]
      unfold n
      have total : mass L ≤ L.length * t := by
        have small : FitsAll L t := fun A ha => sizes A (by simp [ha])
        clear ih room sizes all
        induction L with
        | nil => simp
        | cons A L ind =>
          have lo := small A (by simp)
          have rest := ind (fun B hb => small B (by simp [hb]))
          rw [mass_cons,List.length_cons,Nat.succ_mul]
          omega
      omega
    obtain ⟨M,len,small,seed,exp,cover⟩ := ih
      (fun A ha => sizes A (by simp [ha])) (fun A ha => all A (by simp [ha])) room'
    have sub : S ⊆ T := fun _ h => List.mem_append.mpr (.inl h)
    refine ⟨T::M,by simp [len],?_,?_,?_,?_⟩
    · intro A ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simp only [T,n,List.length_append,List.length_take]
        omega
      exact small A ha
    · intro A ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact fun _ h => sub (all S (by simp) h)
      exact seed A ha
    · intro A ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨T,by simp,sub⟩
      obtain ⟨B,hb,ab⟩ := exp A ha
      exact ⟨B,by simp [hb],ab⟩
    · intro x hx
      rw [← List.take_append_drop n R] at hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ⟨T,by simp,List.mem_append.mpr (.inr hx)⟩
      obtain ⟨B,hb,xb⟩ := cover x hx
      exact ⟨B,by simp [hb],xb⟩

end LocalCover
