import Paper.BilateralMatrix

/-!
# Presentations by arbitrary finite lists of forbidden words
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical

/-- The alphabet is the interval from zero up to the first component. -/
abbrev Presentation := ℕ × List (List ℕ)

def width (s : Presentation) : ℕ := (s.2.map List.length).sum

def words (a : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (List.range a).flatMap fun i => (words a k).map (i :: ·)

theorem words_iff (a k : ℕ) (v : List ℕ) :
    v ∈ words a k ↔ v.length = k ∧ ∀ i ∈ v, i < a := by
  induction k generalizing v with
  | zero => cases v <;> simp [words]
  | succ k ih =>
    cases v with
    | nil => simp [words]
    | cons j v =>
      simp only [words,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨i,hi,w,hw,rfl,rfl⟩
        exact ⟨((ih w).mp hw).1,List.forall_mem_cons.mpr ⟨hi,((ih w).mp hw).2⟩⟩
      rintro ⟨hv,ha⟩
      obtain ⟨hj,hv'⟩ := List.forall_mem_cons.mp ha
      exact ⟨j,hj,v,(ih v).mpr ⟨hv,hv'⟩,rfl,rfl⟩

theorem unique (a k : ℕ) : (words a k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words]
    refine List.nodup_flatMap.mpr ⟨fun i _ => ih.map (fun _ _ e => (List.cons.inj e).2),
      List.nodup_range.imp (fun {i j} h w hi hj => ?_)⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,_,e⟩ := List.mem_map.mp hj
    exact h (List.cons.inj e).1.symm

def catalogue (s : Presentation) := words s.1 (width s + 1)

abbrev Index (s : Presentation) := Fin (catalogue s).length

def atIndex (s : Presentation) (i : Index s) : List ℕ := (catalogue s).get i

theorem atIndex_inj (s : Presentation) : Function.Injective (atIndex s) :=
  fun _ _ e => (unique s.1 (width s + 1)).get_inj_iff.mp e

theorem atIndex_spec {s : Presentation} (i : Index s) :
    (atIndex s i).length = width s + 1 ∧ ∀ a ∈ atIndex s i, a < s.1 :=
  (words_iff _ _ _).mp (List.get_mem _ _)

theorem width_le {s : Presentation} {w : List ℕ} (h : w ∈ s.2) : w.length ≤ width s := by
  have t : w.length ∈ s.2.map List.length := List.mem_map.mpr ⟨w,h,rfl⟩
  unfold width
  generalize s.2.map List.length = l at t ⊢
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp t with e|e
    · exact e.le.trans (Nat.le_add_right _ _)
    · exact (ih e).trans (Nat.le_add_left _ _)

end WilliamsSSE.Paper.Conjugacy.SFT
end
