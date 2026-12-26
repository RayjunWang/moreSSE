import Paper.CornerSmallFactors
import Paper.CostCorners

/-!
# Polynomial bit sizes of the factors and convex summands
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f z : E} {π : E →+* F} {h m k : ℕ}

def pieceBits (s s₀ n α β δ ℓ κ ρ h : ℕ) :=
  liftBits s s₀ α β δ (frameBits s₀ n ℓ κ ρ) h

def summandBits (s h α β η b : ℕ) :=
  atomBits s h α β (precisionBits s h α β η b)

theorem piece_cost {s s₀ n α β δ ℓ κ ρ h : ℕ → ℕ}
    (a : Costed s) (d : Costed s₀) (c : Costed n) (u : Costed α) (v : Costed β)
    (w : Costed δ) (x : Costed ℓ) (y : Costed κ) (z : Costed ρ) (r : Costed h) :
    Costed (fun i => pieceBits (s i) (s₀ i) (n i) (α i) (β i) (δ i)
      (ℓ i) (κ i) (ρ i) (h i)) :=
  liftBits_polynomial a d u v w (frameBits_polynomial d c x y z) r

theorem summand_cost {s h α β η b : ℕ → ℕ}
    (a : Costed s) (d : Costed h) (u : Costed α) (v : Costed β)
    (q : Costed η) (w : Costed b) :
    Costed (fun i => summandBits (s i) (h i) (α i) (β i) (η i) (b i)) := by
  have j := precisionBits_polynomial a d u v q w
  have t := ((Costed.const 0).add (((a.add a).add j).add u)).add (Costed.const 1)
  exact (v.add (j.add (t.mul d))).add (Costed.const 1)

theorem count_bits {a m k : ℕ} (s : Forms.Fits m a) (p : k ≤ m) :
    Forms.Fits (k+1) (a+1) := by
  unfold Forms.Fits at *
  rw [pow_succ]
  have : 0 < 2^a := Nat.pow_pos (by decide)
  omega

end WilliamsSSE.Paper.Corner
end
