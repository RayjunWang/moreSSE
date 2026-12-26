import Paper.CornerWitness

/-! # Polynomial exponents for the two independent bounds in the witness theorem -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}
open Module WilliamsSSE.Lattice
variable {K : Submodule ℚ E} {H B r : ℕ}
variable {G : Type} [Group G] [Finite G]
  {A : Subgroup G} {S T : Set (Loop O)} {O' : Object Ω (π z) (π e)}
open WilliamsSSE.Paper.Routes
variable [Algebra ℚ F] {d ℓ N L M d₀ r₀ s₀ n₀ : ℕ}
  {o' : Basis (Fin s₀) ℚ F} {b : Basis (Fin n₀) ℚ (part (π e))}
variable {c : Basis (Fin n₀) ℚ (part (π f))}

def costBits (s n ℓ u h : ℕ) := (u+0+1) + (1+h+timeBits s n ℓ)
def pathBits (s n ℓ u : ℕ) := Forms.tupleBits s n ℓ + (u+(1+Forms.tupleBits s n ℓ+0+1))+1

omit [Group G] [Finite G] in
theorem cost_bound (h : Forms.Fits M ℓ) (h₀ : Forms.Fits (Nat.card G) n) (s n₀ r : ℕ) :
    Forms.Fits ((Nat.card G+1)*(2*r*time s n₀ M ℓ)) (costBits s n₀ ℓ n r) :=
  (h₀.add Forms.oneBit).mul ((Forms.twoBit.mul (Forms.count _)).mul (time_size _ _ h))

omit [Group G] [Finite G] in
theorem path_bound (h : Forms.Fits M ℓ) (h₀ : Forms.Fits (Nat.card G) n) (s n₀ : ℕ) :
    Forms.Fits (Local.budget (Forms.tuples s n₀ M).length (Nat.card G)) (pathBits s n₀ ℓ n) :=
  Local.estimate h _ _ h₀

def allowance (s n u v a : ℕ) := graphBits s n u v a + a

theorem allowances (s n : ℕ) {u v a : ℕ} (p : Forms.Fits r u) (q : Forms.Fits H v)
    (z : Forms.Fits d a) :
    Forms.Fits (Local.total n (Forms.limit s n r) d (Forms.cap n (room s n r H)))
      (allowance s n u v a) ∧ Forms.Fits d (allowance s n u v a) :=
  ⟨le_trans (size s n p q z) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)),
    le_trans z (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))⟩

end WilliamsSSE.Paper.Corner
end
