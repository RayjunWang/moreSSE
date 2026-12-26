import Paper.CornerSmallDelay

/-! # Clearing a rational witness into a prescribed integral matrix order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
open Williams.PositiveDelay WilliamsSSE.Filtered
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℕ}
  {ψ : E →ₗ[ℚ] Matrix J J ℚ} {η θ q c : ℕ}
  {R : Subring (Matrix J J ℤ)} {T U V X Y : R}

def Reads (ψ : E →ₗ[ℚ] Matrix J J ℚ) (T : R) (n : ℕ) (x : E) (X : R) :=
  up X.val=up T.val^n*ψ x

structure Clock (Λ : Subring E) (z : E) (A : Matrix J J ℕ)
    (ψ : E →ₗ[ℚ] Matrix J J ℚ) (T : R) (q c : ℕ) : Prop where
  val : up T.val = timeOf A^q
  action : ∀ x, ψ (z*x)=up T.val*ψ x
  clears : ∀ x ∈ Λ, ∃ X, Reads ψ T c x X

structure Mark (ψ : E →ₗ[ℚ] Matrix J J ℚ) (T : R) (c : ℕ) (e : E) (U : R) : Prop where
  left : up U.val*ψ e=ψ e
  right : ψ e*up U.val=ψ e
  full : Reads ψ T c e (T^c*U)
  commute : Commute T U

theorem Reads.unique (u : Reads ψ T n x X) (v : Reads ψ T n x Y) : X=Y :=
  Subtype.ext (up_injective (u.trans v.symm))

theorem Reads.later (u : Reads ψ T n x X) (j : ℕ) : Reads ψ T (j+n) x (T^j*X) := by
  rw [Reads,Subring.coe_mul,Subring.coe_pow,map_mul,map_pow,u,pow_add,mul_assoc]

theorem Clock.power (w : Clock Λ z A ψ T q c) (x : E) (k : ℕ) :
    ψ (z^k*x)=up T.val^k*ψ x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc,w.action,ih,pow_succ',mul_assoc]

theorem Clock.read (w : Clock Λ z A ψ T q c) (h : At Λ z k x)
    (p : c+k ≤ n) : ∃ X, Reads ψ T n x X := by
  obtain ⟨X,u⟩ := w.clears _ h
  have v : Reads ψ T (c+k) x X := by rw [Reads,u,w.power,← mul_assoc,← pow_add]
  exact ⟨_,by simpa only [Nat.sub_add_cancel p] using v.later (n-(c+k))⟩

end WilliamsSSE.Paper.Corner
end
