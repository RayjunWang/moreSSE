import Paper.SourceLayout
import Paper.ScalarCost

/-! # Circuit cost of the unpadded output -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}

def genCost (n c : ℕ) :=
  formCost (rowLen n) 0 c + formCost (trials (n+3)) 0 (formCost n 0 0)
variable (f : Vec n → Vec n)
theorem generation (p : Builds (coord n) (read f (coord n)) c) :
    Out (seedCode f) (genCost n c) (publicCode f) (generate f) := by
  have h := Out.identity (seedCode f)
  have a : Out (seedCode f) 0 (auxCode f) (fun z => z.2) := h.right
  have all : Out (seedCode f) c (rowsCode n) (fun z => f ∘ z.1) := by
    apply Out.parallel
    intro j
    have o := (h.left.atIdx j).bus.call p
    rw [Nat.mul_zero,zero_add] at o
    exact o.out
  have head₀ := a.right.left.bus.toe (all.encode (row_layout n))
  refine Out.pair (a.bound (Nat.zero_le _))
    (Out.pair ((head₀.bound (Nat.le_add_right _ _)).out) (Out.columns ?_))
  intro i
  have u : Bus (seedCode f) (formCost n 0 0)
      (fun z => rawBit z.1 (z.2.1 i)) :=
    fun j => (h.left.atIdx j).bus.inner ((a.left.atIdx i).atIdx j).bus
  exact ((a.right.right.column i).toe u).bound (Nat.le_add_left _ _)

theorem poly_id_nat : Poly id := ⟨1,Filter.Eventually.of_forall fun _ => by simp⟩

theorem poly_offset (a : ℕ) : Poly (fun n => n+a) :=
  poly_id_nat.add (poly_const a)

theorem poly_budget : Poly budgetLen :=
  (poly_const 4096).mul ((poly_offset 3).pow 7)

theorem poly_trials : Poly (fun n => trials (n+3)) :=
  (poly_const 128).mul ((poly_offset 3).pow 5)

theorem poly_rowLen : Poly rowLen := poly_trials.mul poly_id_nat

theorem poly_form {u v w : ℕ → ℕ} (p : Poly u) (q : Poly v) (r : Poly w) :
    Poly (fun n => formCost (u n) (v n) (w n)) :=
  p.mul (((q.add r).add (poly_const 1)).add (poly_const 1))

theorem poly_gen {c : ℕ → ℕ} (p : Poly c) :
    Poly (fun n => genCost n (c n)) :=
  (poly_form poly_rowLen (poly_const 0) p).add
    (poly_form poly_trials (poly_const 0) (poly_form poly_id_nat (poly_const 0) (poly_const 0)))

end SSEID.Hill
end
