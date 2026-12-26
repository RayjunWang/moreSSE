import Paper.NamedRequests

/-! # A finite window for a list of constraints on points -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open Decoration
variable {xs : List (Request m n)} {e : D B ≃ₗ[ℤ] D A}

def width (xs : List (Request m n)) : ℕ :=
  xs.foldr (fun x t => max (x.1.1+1) t) 0

theorem length_le {x : Request m n} (h : x ∈ xs) : x.1.1+1 ≤ width xs := by
  induction xs with
  | nil => cases h
  | cons y l ih =>
    change _ ≤ max (y.1.1+1) (width l)
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    exact le_trans (ih h) (le_max_right _ _)

def window (xs : List (Request m n)) :=
  max (Primitive.cutoff (m*m+m*m)) (width xs)

theorem tail (a : PrimitiveGraph A) (h : ¬ (m=1 ∧ A=1)) (xs : List (Request m n)) :
    SG.Tail A (window xs) :=
  fun d _ hd => Primitive.quadratic_tail a h d ((le_max_left _ _).trans_lt hd)

def Responds (f : Moves A B) (xs : List (Request m n)) :=
  ∀ x ∈ xs, ∃ (d : ℕ) (_ : NeZero d), Sends x (f d).iso

theorem responds_iff (h : width xs ≤ N) (f : Moves A B) :
    Responds f xs ↔ ∀ x ∈ xs, ∃ i, Sends x (inspect N f i) := by
  constructor
  · intro r x hx
    obtain ⟨d,nd,t⟩ := r x hx
    have z : d ≤ N := by
      obtain ⟨a,g,_⟩ := t
      exact (Nat.le_of_dvd (Nat.succ_pos _) g.period).trans ((length_le hx).trans h)
    cases d with
    | zero => exact (nd.out rfl).elim
    | succ d => exact ⟨⟨d,z⟩,t⟩
  intro r x hx
  obtain ⟨i,t⟩ := r x hx
  exact ⟨i.val+1,inferInstance,t⟩

end WilliamsSSE.Paper.Named
end
