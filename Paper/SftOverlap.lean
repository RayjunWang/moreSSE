import Paper.SftGraph

/-!
# Recovering an infinite sequence by reading the first letters
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical
variable {s t : Presentation} {k : ℕ}

def windowAt (y : (graph s).X) (i : ℤ) : List ℕ := atIndex s (y.val i)

def first (y : (graph s).X) (i : ℤ) : ℕ := (windowAt y i).headD 0

theorem follows (y : (graph s).X) (i : ℤ) :
    overlap s (windowAt y i) (windowAt y (i+1)) := y.property i

theorem length_at (y : (graph s).X) (i : ℤ) :
    (windowAt y i).length = width s + 1 :=
  (atIndex_spec (s := s) (y.val i)).1

theorem decompose (y : (graph s).X) (i : ℤ) :
    windowAt y i = first y i :: (windowAt y (i+1)).take (width s) := by
  rw [← (follows y i).1,first]
  have h := length_at y i
  generalize windowAt y i = v at h ⊢
  cases v with
  | nil => simp at h
  | cons a l => rfl

theorem first_bound (y : (graph s).X) (i : ℤ) : first y i < s.1 := by
  have h : first y i ∈ windowAt y i := by rw [decompose y i]; exact List.mem_cons_self
  exact (atIndex_spec (s := s) (y.val i)).2 _ h

theorem prefix_block (y : (graph s).X) (i : ℤ) (h : k ≤ width s + 1) :
    (windowAt y i).take k = block (first y) i k := by
  induction k generalizing i with
  | zero => simp only [List.take_zero,block]
  | succ k ih =>
    rw [decompose y i,List.take_succ_cons,List.take_take, min_eq_left (by omega),block]
    exact congrArg (first y i :: ·) (ih _ (by omega))

theorem recover_block (y : (graph s).X) (i : ℤ) :
    block (first y) i (width s+1) = windowAt y i := by
  rw [← prefix_block y i le_rfl,← length_at y i,List.take_length]

def read (y : (graph s).X) : X s :=
  ⟨first y,first_bound y,fun i w hw => by
    rw [← prefix_block y i (Nat.le_succ_of_le (width_le hw))]
    exact (follows y i).2 w hw⟩

def blockEquiv (s : Presentation) : X s ≃ (graph s).X where
  toFun := encode
  invFun := read
  left_inv x := by
    apply Subtype.ext
    funext i
    change (atIndex s (locate x i)).headD 0 = _
    rw [locate_eq]
    rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    apply atIndex_inj s
    change atIndex s (locate (read y) i) = _
    rw [locate_eq]
    exact recover_block y i

end WilliamsSSE.Paper.Conjugacy.SFT
end
