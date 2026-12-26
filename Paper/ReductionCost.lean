import Paper.VoteCost
import Paper.QueryCost

/-! # Gate count of the inner product reduction -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}

theorem majority_as_bit (p : Vec k → B) :
    bit (majority p) = decide (Fintype.card (Vec k) / 2 + 1 ≤
      count (fun j (_ : Unit) => bit (p j)) univ ()) := by
  have b (v : B) : bit v = true ↔ v = 1 := by
    rcases cases_bit v with rfl|rfl <;> decide
  have u : 1/2 < avg (fun j => hit (p j = 1)) ↔
      Fintype.card (Vec k) / 2 + 1 ≤ (univ.filter (fun j => p j = 1)).card := by
    rw [avg_hit,Fintype.card_subtype,div_lt_div_iff₀ (by norm_num)
      (by exact_mod_cast (Fintype.card_pos (α:=Vec k))),one_mul]
    norm_cast
    omega
  have e : count (fun j (_ : Unit) => bit (p j)) univ () = (univ.filter (fun j => p j = 1)).card := by
    simp only [count,b]
  rw [e]
  unfold majority
  split
  next h => rw [decide_eq_true (u.mp h)]; rfl
  next h => rw [decide_eq_false (mt u.mpr h)]; rfl

theorem signal_majority {p : X → Vec k → B}
    (h : ∀ z, Signal S c (fun x => p x z)) :
    Signal S (voteCost (2^k) c) (fun x => majority (p x)) := by
  let v := fun z x => bit (p x z)
  let j := Fintype.card (Vec k) / 2 + 1
  have q := threshold v (S:=S) (c:=c) h j (by unfold j;omega)
  have e : (fun x => bit (majority (p x))) = fun x => decide (j ≤ count v univ x) :=
    funext fun x => majority_as_bit (p x)
  unfold Signal
  rw [e,← vec_card]
  exact q

def reductionCost (n k c : ℕ) := n * voteCost (2^k) (sampleCost n c)

theorem compute_reduced (f : Vec n → Vec n) (t : Public f → Bool)
    (h : Builds (publicCode f) (single t) c) (q : Focus f k) :
    Builds (coord n) (read (reduced f t q) (coord n)) (reductionCost n k c) := by
  apply Bus.bundle
  intro i
  exact signal_majority (sample_cost f t h q i)

theorem poly_reduction {k c : ℕ → ℕ} (p : Poly (fun n => 2^k n)) (b : Poly c) :
    Poly (fun n => reductionCost n (k n) (c n)) := by
  have h : Poly (fun n => testCost n (c n)) :=
    (poly_budget.mul (poly_form poly_rowLen (poly_const 0) (poly_const 0))).add b
  have u : Poly (fun n => sampleCost n (c n)) :=
    (h.add (poly_const 0)).add (poly_const 1)
  exact poly_id_nat.mul (p.mul ((p.add (poly_const 2)).mul (u.add (poly_const 2))))

end SSEID.Hill
end
