import Paper.NormalFreeSites

/-!
# Independent control on both members of the same normalized pair
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open Williams.PositiveDelay Williams.Components Bridge
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

variable {p : Parameters t q m N l j h ν R₀ ρ}
  {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U} {Y : Equipped X p.c}

theorem Together.independent (d : Together T A B p Y) :
    ∃ e : Requested A N (2^p.T) ↪ Stations X.L,
      (∀ a, markedList (2^p.T) X.x.D Y.i (e a) = Polynomial.X^(duration a)) ∧
      ∀ {M : Type} [AddCommGroup M] [Module Bridge.Z M] {g : Fin m → M} {g' : Fin n → M},
        Model (turn (ints A)) g → Model (turn (ints B)) g' →
        FreeAt p.s p.r p.R p.f (2^p.T) (center (central t p.n)) p.w
          (markedList (2^p.T) X.x.D Y.i) A g Y.x.board (basic (2^p.T) Y.x.D) e ∧
        FreeAt p.s p.r p.R p.f (2^p.T) (center (central t p.n)) p.w
          (markedList (2^p.T) X.x.D Y.i) B g' Y.y.board (basic (2^p.T) Y.x.D) e := by
  obtain ⟨e,h,k⟩ := d.instructions
  refine ⟨e,h,?_⟩
  intro M _ _ g g' a b
  obtain ⟨x,y⟩ := d.phases a b
  exact ⟨x.freely k,y.freely k⟩

end WilliamsSSE.Paper.Normalization
end
