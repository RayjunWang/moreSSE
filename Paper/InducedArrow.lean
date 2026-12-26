import Paper.InducedCore

/-! # From a concrete lift with a prescribed transport to an arrow -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Williams.Restriction.Truncation Matrix
open Williams.PositiveDelay WilliamsSSE.Bridge
open Action Subdivision Rounding.Hub Polynomial
variable {I J K M Λ : Type} {k n m r N : ℕ} [AddCommGroup M] [Module Z M]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {g : I → M} {f : J → M} {x : K → M}
  {α : Fin m ≃ I} {β : Fin n ≃ J} {γ : Fin r ≃ K}
  {u : Periods.Moves (number A α) (number B β)} {v : Periods.Moves (number B β) (number C γ)}
variable [Fintype I] [Fintype J] [Fintype K]

open Phase
variable [DecidableEq I]
  {F₀ F₁ : ℕ → Matrix I I ℕ} {q q' : Board I} {z₀ : Z} {C₁ C₂ : Matrix I I Z}
theorem on_generators (a : Expansion F₀) (b : Expansion F₁) {y : (I ⊕ b.R) → M}
    (d : Model (turn (ints b.graph)) y)
    {e : Fin n ≃ I ⊕ a.R} {f : Fin m ≃ I ⊕ b.R}
    {u : Periods.Moves (number b.graph f) (number a.graph e)}
    (t : Induced a.graph b.graph (first I a.R) (first I b.R) (castM C₁) e f u) :
    ∃ x, Arrow b.graph a.graph y x f e u ∧ seeds x = Marks.cols (seeds y) C₁ := by
  obtain ⟨_,n,W,l,w⟩ := t
  rw [← cast_const,← cast_const,← series_X,← map_pow series Polynomial.X n,← cast_smul,
    ← cast_mul] at w
  have e := d.of_modulo w
  refine ⟨_,⟨n,W,l,rfl⟩,?_⟩
  rw [cols_smul,ints_mul,cm_mul,cols_mul,cols_mul] at e
  unfold seeds
  rw [cols_scaled]
  exact e

theorem on_core {a : Expansion (code (q'.graph z₀))}
    {b : Expansion (code (q.graph z₀))} {y : (Option I ⊕ b.R) → M}
    (d : Model (turn (ints b.graph)) y)
    {L₀ : Matrix (Slots I) (Slots I) Z}
    {e : Fin n ≃ Option I ⊕ a.R} {f : Fin m ≃ Option I ⊕ b.R}
    {u : Periods.Moves (number b.graph f) (number a.graph e)}
    (t : Induced a.graph b.graph (first (Option I) a.R) (first (Option I) b.R) (read L₀) e f u) :
    ∃ x, Arrow b.graph a.graph y x f e u ∧ coreNames x = Marks.cols (coreNames y) L₀ := by
  obtain ⟨x,w,v⟩ := on_generators a b d (C₁ := L₀.submatrix (names I) (names I)) t
  refine ⟨x,w,?_⟩
  have e : seeds y = coreNames y ∘ names I := by funext i;simp [coreNames]
  rw [e,rename] at v
  funext i
  simp only [coreNames,Function.comp_apply,v,Equiv.apply_symm_apply]

theorem induced_change (h : Change k z₀ q' q C₁ C₂) (r : q'.Primitive z₀)
    (a : Expansion (code (q'.graph z₀))) (b : Expansion (code (q.graph z₀)))
    {y : (Option I ⊕ b.R) → M} (d : Model (turn (ints b.graph)) y)
    {e : Fin n ≃ Option I ⊕ a.R} {f : Fin m ≃ Option I ⊕ b.R}
    {u : Periods.Moves (number b.graph f) (number a.graph e)}
    (t : Induced a.graph b.graph (first (Option I) a.R * marks I)
      (first (Option I) b.R * marks I) (castM C₁) e f u) :
    ∃ x, Arrow b.graph a.graph y x f e u ∧ coreNames x =
      Marks.cols (coreNames y) (left C₁ h.col) := by
  have g := Bridge.lift h.eqn
  have v := Induced.cores h.source h.target (generates_marks h.source
    (q'.bezout z₀ r.leave)) g.left g.right g.eqn (upper_action _ _) a b t
  rw [← read_left] at v
  exact on_core d v


end WilliamsSSE.Paper.Decoration
end
