import Paper.RowRational

/-! # Successive saturated image lattices of a signed word -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {P : Rect m n} {Q : Rect n k}
variable {X : Rect m m} {Y : Rect n n} {r : ℕ}

/-- An integral reduced echelon basis of the rational image of the given power.
The last field identifies the intersection with the ambient integer lattice. -/
structure Image (X : Rect m m) (r : ℕ) (P : Rect m n) : Prop where
  echelon : Echelon P
  independent : Function.Injective (rational P).mulVec
  spans : Set.range (rational P).mulVec = Set.range (rational (X^r)).mulVec
  basis : ∀ x : Fin m → ℤ, lift x ∈ Set.range (rational (X^r)).mulVec ↔
    ∃! y : Fin n → ℤ, P *ᵥ y = x

/-- The prefix of forward factors and the reverse prefix of backward factors. -/
structure Frame (X : Rect m m) (r : ℕ) (P : Rect m n) (Y : Rect n n) : Prop where
  echelon : Echelon P
  factors : ∃ Q : Rect n m, OntoQ Q ∧ X^r = P*Q
  square : X*P = P*Y

theorem initial (X : Rect m m) : Frame X 0 1 X :=
  ⟨echelon_one,⟨1,onto_one,by simp⟩,by simp⟩

theorem Frame.next {R : Rect n k} {S : Rect k n} (w : Frame X r P (R*S))
    (h : Regular R S) : Frame X (r+1) (P*R) (S*R) := by
  obtain ⟨Q,a,b⟩ := w.factors
  refine ⟨w.echelon.mul h.1,⟨S*Q,h.2.mul a,?_⟩,?_⟩
  · rw [pow_succ',b,← Matrix.mul_assoc,w.square]
    simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,w.square]
    simp only [Matrix.mul_assoc]

theorem Frame.basis (w : Frame X r P Y) : Image X r P := by
  obtain ⟨Q,a,b⟩ := w.factors
  have u : Set.range (rational P).mulVec = Set.range (rational (X^r)).mulVec := by
    rw [b,rational_mul]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := a.surjective y
      exact ⟨z,(mulVec_mulVec z _ _).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,mulVec_mulVec y _ _⟩
  refine ⟨w.echelon,w.echelon.injective,u,fun x => ?_⟩
  rw [← u]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨v,rfl⟩ := w.echelon.integral h
    refine ⟨v,lift_inj ((apply_lift P v).trans h),?_⟩
    intro z t
    apply lift_inj
    apply w.echelon.injective
    rw [← apply_lift,t,h]
  · rintro ⟨y,rfl,_⟩
    exact ⟨_,(apply_lift P y).symm⟩

end WilliamsSSE.Paper.RowTest
end
