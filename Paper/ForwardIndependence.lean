import Paper.ForwardMixing

/-! # Signed independence and periodic agreement without a kernel-size calculation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {g : D A ≃ₗ[ℤ] D B} {f : D B ≃ₗ[ℤ] D C}

theorem decorated {v : SG.Vector N} {a : ℕ} {P : Mat m n} {u : Moves A B}
    (w : WordValue N g v) (q : Delayed A B a P u) (e : Models g.symm.toLinearMap P a) :
    v = (SG.plan N).value (inspect N u) :=
  vector_unique w (q.vector N e)

open WilliamsSSE.Bridge
variable {M : Type} [AddCommGroup M] [Module Z M]
  {X : Matrix (Fin m) (Fin m) ℤ} {Y : Matrix (Fin n) (Fin n) ℤ}
  {x : Fin m → M} {y : Fin n → M}

theorem signed_integral (N : ℕ) (p : Model (Bridge.turn X) x) (q : Model (Bridge.turn Y) y) :
    ∃! v, Charge (SG.rule N) X Y x y v := by
  obtain ⟨v,r⟩ := charge_exists (SG.rule N) p q
  exact ⟨v,r,fun _ t => Charge.unique p t r⟩

end WilliamsSSE.Paper.Forward
end
