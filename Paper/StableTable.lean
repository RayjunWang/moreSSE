import Paper.StableGrow

/-! # A bounded multiplication table and a common scale for all observations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {n m q k : ℕ}
open WilliamsSSE.Lattice
open WilliamsSSE.Linear (Height)
variable {a : Gauge (Matrix J J ℚ)} {u d v r H : ℕ}
variable {t P : algebra A l} {Y : Matrix J J ℤ}
  {g : Gauge (algebra A l)} {o : Basis (Fin m) ℚ (algebra A l)}
  {x y : algebra A l} {X : Matrix J J ℤ} {b : ℕ}

theorem integral_models (p : Projection t P n) (h : Peak a entry)
    (s : ∀ x, g x=(d:ℚ)*a x.val) (v : up Y=d • P.val)
    (w : SmallBasis (adjoin (embed A l).range p).toAddSubgroup g H o)
    (u : Forms.Fits H r) :
    ∃ W : Fin m → Matrix J J ℤ,
      (∀ i, up (W i)=(d:ℚ) • (o i).val) ∧ ∀ i, Height (W i) (2^r) := by
  choose W l using fun i => clear_all p v (w.belongs i)
  refine ⟨W,l,fun i => ?_⟩
  apply (height h).mp
  rw [← reads s (l i)]
  exact (w.small i).trans (by unfold Forms.Fits at u;exact_mod_cast u)

theorem table (p : Projection t P n) (h : Peak a entry)
    (s : ∀ x, g x=(d:ℚ)*a x.val) (hd : 0<d)
    (z : discrete (adjoin (embed A l).range p).toAddSubgroup g)
    (w : SmallBasis (adjoin (embed A l).range p).toAddSubgroup g H o)
    (u : Forms.Fits H r) {W : Fin m → Matrix J J ℤ}
    (v : ∀ i, up (W i)=(d:ℚ) • (o i).val) (c : ∀ i, Height (W i) (2^r)) :
    Forms.ProductBound o (2^coeffBits m r (mulBits (Fintype.card J) r r)) := by
  intro i j k
  have l := (reads_twice hd s (v i) (v j)).trans ((height h).mpr (multiply (c i) (c j)))
  exact coefficients z w u l le_rfl k

end WilliamsSSE.Paper.StableOrder
end
