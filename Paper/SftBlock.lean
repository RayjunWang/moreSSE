import Paper.SftLists

/-!
# The sliding block of a two-sided sequence
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical
variable {s t : Presentation} {k : ℕ}

def block (x : ℤ → ℕ) (i : ℤ) : ℕ → List ℕ
  | 0 => []
  | n+1 => x i :: block x (i+1) n

theorem block_length (x : ℤ → ℕ) (i : ℤ) (k : ℕ) : (block x i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [block,List.length_cons,ih]

theorem block_bound {a : ℕ} {x : ℤ → ℕ} (h : ∀ i, x i < a) (i : ℤ) (k : ℕ) :
    ∀ u ∈ block x i k, u < a := by
  induction k generalizing i with
  | zero => simp [block]
  | succ k ih => exact List.forall_mem_cons.mpr ⟨h i,ih (i+1)⟩

theorem block_take {j k : ℕ} (h : j ≤ k) (x : ℤ → ℕ) (i : ℤ) :
    (block x i k).take j = block x i j := by
  induction j generalizing i k with
  | zero => simp only [List.take_zero,block]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => simp only [block,List.take_succ_cons,ih (Nat.le_of_succ_le_succ h)]

/-- Out-of-alphabet forbidden words have no occurrences. The empty word
has an occurrence at every integer, so forbidding it gives the empty shift. -/
def Legal (s : Presentation) (x : ℤ → ℕ) :=
  (∀ i, x i < s.1) ∧ ∀ (i : ℤ), ∀ w ∈ s.2, block x i w.length ≠ w

abbrev X (s : Presentation) := {x : ℤ → ℕ // Legal s x}

theorem block_shift (x : ℤ → ℕ) (i : ℤ) (k : ℕ) :
    block (fun j => x (j+1)) i k = block x (i+1) k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [block,ih]

def advance (x : X s) : X s :=
  ⟨fun j => x.val (j+1),fun i => x.property.1 (i+1),fun i w hw => by
    rw [block_shift]; exact x.property.2 _ w hw⟩

end WilliamsSSE.Paper.Conjugacy.SFT
end
