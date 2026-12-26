import Paper.DeliveryClock

/-! # An integral matrix model with the same scale as the projection -/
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

theorem matrix_basis (p : Projection t P n) (hd : 0<d)
    (b : Forms.Fits d (minorBits (Fintype.card J) u))
    (e : up Y=d • P.val) (c : Height Y (2^projectionBits (Fintype.card J) u))
    (z : Height A (2^u)) (j : finrank ℚ (algebra A l)=m) :
    ∃ o : Basis (Fin m) ℚ (algebra A l), Sized p o u ∧
      ∃ W : Fin m → Matrix J J ℤ,
        (∀ i, up (W i)=(d:ℚ) • (o i).val) ∧
        ∀ i, Height (W i) (2^basisBits (Fintype.card J) m u) := by
  let S := Fintype.card J
  obtain ⟨a,h⟩ := exists_peak J
  obtain ⟨g,f,s⟩ := measure p e hd h
  obtain ⟨o,i,w⟩ := from_span j f (grow p h s z)
  have j' : Forms.Fits (m*(d*2^orderBits S u)) (basisBits S m u) :=
    (Forms.count m).mul (b.mul le_rfl)
  obtain ⟨W,v,l⟩ := integral_models p h s e w j'
  exact ⟨o,⟨i,table p h s hd f w j' v l,projector p h s f w j' e c,entries P hd e c v l⟩,W,v,l⟩

end WilliamsSSE.Paper.StableOrder
end
