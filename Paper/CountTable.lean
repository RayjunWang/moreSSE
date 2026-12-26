import Paper.CountPeriod

/-! # Evaluating least-period populations in polynomial space -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
open Finset WilliamsSSE.Periods
variable {N d : X → ℕ} {F : ∀ x, SG.Vector (N x)}

theorem Data.census (a : Data Γ A η) (s : Short Γ k) (r : Can Γ k) :
    Can Γ (fun x => count (k x+1) (A x)) := by
  have t : Can Γ (fun x => ∑ j ∈ range (k x+1), (A x^(j+1)).trace) := by
    refine (r.add (.lit 1)).sum ?_
    intro Y Δ v j c e
    exact (a.pull v).trace (((s.pull v).mono fun y => Nat.le_of_lt_succ (e y)).add (.const 1))
      (c.add (.lit 1))
  refine r.table (D:=fun _ l i => i ≤ l) (u:=fun x _ i => count (i+1) (A x)) s r
    (fun _ => le_rfl) ?_ ?_
  · refine ⟨_,r.bound.add t.bound,fun x l i e b => ⟨(b.trans e).trans (Nat.le_add_right ..),?_⟩⟩
    have h : count (i+1) (A x) ≤ (A x^(i+1)).trace := by
      rw [census_trace]
      exact Nat.le_add_left _ _
    exact h.trans ((single_le_sum (f:=fun j => (A x^(j+1)).trace)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le (b.trans e)))).trans
        (Nat.le_add_left _ _))
  intro Y Δ v l i c p e b h
  have d := (a.pull v).trace (((s.pull v).mono fun y => (b y).trans (e y)).add (.const 1))
    (p.add (.lit 1))
  have z : Can Δ (fun y => ∑ j ∈ range (i y),
      if j+1 ∣ i y+1 then count (j+1) (A (v y)) else 0) := by
    refine p.sum ?_
    intro Z Θ w j g q
    have r₀ := h w g (fun z => (Nat.zero_le _).trans_lt ((q z).trans_le (b _)))
      (fun z => Nat.le_sub_one_of_lt ((q z).trans_le (b _)))
    exact ((g.add (.lit 1)).dvd ((p.pull w).add (.lit 1))).ite r₀ (.lit 0)
  exact (d.sub z).congr fun y => by rw [census_trace,Nat.add_sub_cancel_left]

end WilliamsSSE.Paper.Machine
end
