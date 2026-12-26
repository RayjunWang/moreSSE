import Paper.TimePerron

/-! # Correctness for positive, zero and negative row products -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Perron
open Matrix Williams.PositiveDelay
open ShortLag (digits)
open Machine.Binary
open PerronTest
variable {X : Type} {Γ : View X} {m n a b : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {y : ∀ x, Fin (m x) → ℤ}

open _root_.WilliamsSSE.Paper.Oscillation

theorem bounds (x : OrbitInput) :
    (∀ i j, x.1.2 i j ≤ 2^precision x) ∧ ∀ i, (x.2 i).natAbs ≤ 2^precision x := by
  have e := Length.orbit_low x
  unfold orbitSize ShortLag.size vectorSize at e
  constructor
  · intro i j
    have c := Finset.single_le_sum (f:=fun i => ∑ j, digits (x.1.2 i j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have d := Finset.single_le_sum (f:=fun j => digits (x.1.2 i j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (fits _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold precision;omega))
  · intro i
    have c := Finset.single_le_sum (f:=fun i => digits (x.2 i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (fits _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold precision;omega))

theorem sign_eq {x : OrbitInput} {w v : Fin x.1.1 → ℝ} {j : Fin x.1.1}
    {r : ℝ} {q : ℕ} (p : Normal x.1.2 r w v j) (a : ∀ i j, 0 < (x.1.2 ^ q) i j) :
    sign x = let y := w ⬝ᵥ (fun i => (x.2 i : ℝ))
             if 0 < y then 2 else if y < 0 then 0 else 1 := by
  obtain ⟨u,b⟩ := bounds x
  have c : ∀ i, ((-x.2) i).natAbs ≤ 2^precision x := by simpa using b
  have t : (fun i => ((-x.2) i : ℝ)) = -(fun i => (x.2 i : ℝ)) := by ext; simp
  simp only [sign,dot_test p a u b,dot_test p a u c,t,dotProduct_neg,neg_pos]

theorem primitive (x : OrbitInput) (p : Williams.Components.PrimitiveGraph x.1.2) :
    ∃ r w v j, Normal x.1.2 r w v j ∧
      sign x = let z := w ⬝ᵥ (fun i => (x.2 i : ℝ))
               if 0 < z then 2 else if z < 0 then 0 else 1 := by
  obtain ⟨u,q,g,h⟩ := p
  have t (i j) := Nat.pos_of_ne_zero (h i j)
  obtain ⟨r,w,v,j,b⟩ := normal g t
  exact ⟨r,w,v,j,b,sign_eq b t⟩

end WilliamsSSE.Paper.Fast.Perron
end
