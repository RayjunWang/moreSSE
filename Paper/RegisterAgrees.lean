import Paper.RegisterCapped

/-! # Width bounds preserve the values in a certified run -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}

theorem walk_eq {a : ℕ → ℕ} {s d : ℕ} {step : ℕ → ℕ → ℕ}
    (h : s=a 0) (t : ∀ i, i<d → step i (a i)=a (i+1)) : walk s step d=a d := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [walk,ih (fun i u => t i (Nat.lt_succ_of_lt u)),t d (by omega)]

theorem pages_eq {E : Env} {F : Feed} {d : ℕ} {step : (ℕ → ℕ) → ℕ → ℕ → ℕ}
    {T : ℕ → Cells} (h : Extends E F) (e : ∀ k r, ¬ T 0 k r)
    (p : ∀ l, l ≤ d → ∀ k r, T (l+1) k r → ∀ G, Extends (T l::E) G →
      step (G 0) l k = r) (l : ℕ) (u : l ≤ d+1) (k r : ℕ)
    (s : T l k r) : pages step l k = r := by
  induction l generalizing k r with
  | zero => exact (e k r s).elim
  | succ l ih =>
    exact p l (by omega) k r s _ (h.push (h:=pages step l) (ih (by omega)))

theorem Run.agrees {b x y : ℕ} {E : Env} {u : Term}
    (h : Run (2^b) E u x y) {F : Feed} (e : Extends E F) : u.clipped b F x=y := by
  induction h generalizing F with
  | input s => exact min_eq_left s
  | lit _ s => exact min_eq_left s
  | binary _ _ _ s j k => rw [Term.clipped,j e,k e,min_eq_left s]
  | yes _ _ j k => rw [Term.clipped,j e,if_pos rfl,k e]
  | no _ t _ j k => rw [Term.clipped,j e,if_neg t,k e]
  | bind _ _ j k => rw [Term.clipped,j e,k e]
  | loop a _ _ _ j k l =>
    rw [Term.clipped,j e]
    exact walk_eq (k e) (fun i t => l i t e)
  | ask _ t s j => rw [Term.clipped,j e,e 0 _ (by simp) _ _ t,min_eq_left s]
  | outer _ j => exact j e.pop
  | @table E x d i y u v w T z _ _ cap _ out j k l =>
    rw [Term.clipped,j e,k e,min_eq_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap)]
    refine pages_eq e z ?_ (d+1) le_rfl _ _ out
    intro n t a r s G f
    exact l n t a r s (e.push (h:=G 0) (f 0 _ (by simp)))

end WilliamsSSE.Paper.Machine
end
