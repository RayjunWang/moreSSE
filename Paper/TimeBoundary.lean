import Paper.TimeProduct

/-! # Binary search by recovering the next digit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem nextDigit (x i : ℕ) :
    (if (2*(x/2^(i+1))+1)*2^i≤x then 2*(x/2^(i+1))+1 else 2*(x/2^(i+1)))=x/2^i := by
  simp only [← Nat.le_div_iff_mul_le (show 0<(2:ℕ)^i from Nat.pow_pos (by decide)),halfAt]
  split <;> omega

theorem Quick.boundary (p : Quick n s d) (h : ∀ x, f x≤d x)
    (v : ∀ {Y : Type} (o : Y → X) {r : List (Y → ℕ)} {i : Y → ℕ},
      (∀ {a}, Quick n s a → Quick (n ∘ o) r (fun y => a (o y))) →
      Quick (n ∘ o) r i → Quick (n ∘ o) r (fun y => if i y≤f (o y) then 0 else 1)) :
    Quick n s f := by
  let u := fun x (i : ℕ) => f x/2^i
  refine (p.size.descend (small_size p.bound) (u:=u) ?_ p.bound
    (fun _ _ _ => (Nat.div_le_self ..).trans (h _)) ?_).congr (fun _ => by simp [u])
  · exact (lit 0).congr fun x => (emptyTop (Nat.size_le_size (h x))).symm
  intro lift a i t
  have j := v Sigma.fst lift (a.twice.inc.left i t)
  refine (j.ite a.twice.inc a.twice).congr fun y => ?_
  have e (P : Prop) [Decidable P] (a b : ℕ) :
      (if (if P then 0 else 1 : ℕ)=0 then a else b) = if P then a else b := by
    by_cases h : P <;> simp [h]
  rw [e]
  exact nextDigit ..

end WilliamsSSE.Paper.Fast
end
