import Paper.CornerScale
import Paper.CornerDenominator

/-! # Clearing all entries of a projected map with the same exponent -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {a : Gauge (part e)} {r H N : ℕ}
variable {M R ℓ : ℕ}

theorem Den.clear (u : Forms.Integral Λ.toAddSubgroup o) (p : z ∈ Λ)
    (h : Den Λ o ℓ k x) (v : Inside Λ z x) :
    z^(s*ℓ)*x ∈ Λ := by
  obtain ⟨m,a,j,b,_⟩ := h
  exact clears_by u p a b v
    (Nat.mul_le_mul_left _ ((Nat.clog_le_iff_le_pow (by decide)).mpr j))

theorem cleared (u : BasisSize Λ o e b N) (v : BasisSize Λ o f c H) (p : z ∈ Λ)
    (w : Pair Λ z e f) (h : Frames.Low ℓ (w.matrix b c)) :
    z^(s*ℓ)*w.forward ∈ Λ :=
  (measured u v (Forms.count _) (Forms.count _) w.src h).clear u.order p w.start

theorem two_sided (u : BasisSize Λ o e b N) (v : BasisSize Λ o f c H) (p : z ∈ Λ)
    (w : Pair Λ z e f) {U : (Local.Mat n)ˣ}
    (h : Frames.Size ℓ U) (h₁ : (U:Local.Mat n) = w.matrix b c)
    (h₂ : (↑U⁻¹:Local.Mat n) = w.flip.matrix c b) :
    z^(s*ℓ)*w.forward ∈ Λ ∧ z^(s*ℓ)*w.back ∈ Λ :=
  ⟨cleared u v p w (h₁ ▸ h.1),cleared v u p w.flip (h₂ ▸ h.2)⟩

end WilliamsSSE.Paper.Corner
end
