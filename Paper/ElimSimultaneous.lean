import Paper.ElimEstimate

/-! # Simultaneous kernel and lifting estimates for bounded integral equations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Elimination
open WilliamsSSE.Lattice Module Matrix
open WilliamsSSE.Linear (Height)
variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] {L : AddSubgroup V}
  {a : Gauge V} {F : I → Dual ℚ V} {n h m u d k j r H t w : ℕ}
  {b : Basis (Fin n) ℚ V} {X : Matrix I (Fin n) ℤ} {Y : Matrix (Fin n) I ℤ}
  {W : Submodule ℚ V}

variable [FiniteDimensional ℚ V]

theorem solve (p : SmallBasis L a (h:ℚ) b) (f : Equations L a m F)
    (c : ∀ z, z ∈ W ↔ ∀ i, F i z=0)
    {m₀ h₀ : ℕ} (r : Forms.Fits m m₀) (s : Forms.Fits h h₀) :
    let j := Fintype.card I
    Built L a (2^smallBits n j m₀ h₀) W ∧
      ∀ {w w₀ : ℕ}, Forms.Fits w w₀ → ∀ x ∈ L, (∀ i, |F i x|≤(w:ℚ)) →
        ∃ y ∈ L, x-y ∈ W ∧ a y ≤ ((2^liftBits n j m₀ h₀ w₀:ℕ):ℚ) := by
  intro j
  obtain ⟨X,g,hx⟩ := matrix p f r s
  obtain ⟨Y,d,nz,eq,l,z⟩ := StableOrder.positive_pivot hx
  have sizeY : Forms.Fits (2^Pivot.inverseBits j (m₀+h₀)) (Pivot.inverseBits j (m₀+h₀)) := le_rfl
  have u : Built L a (2^smallBits n j m₀ h₀) W :=
    (kernel p f c eq g l nz).mono (cost_bound n j r s z sizeY)
  refine ⟨u,?_⟩
  intro w w₀ t x q v
  obtain ⟨y,i,j₁,e⟩ := fibre p c eq g l nz u q v
  have s₀ : Forms.Fits (2^smallBits n j m₀ h₀) (smallBits n j m₀ h₀) := le_rfl
  have b₀ := ((Forms.count n).mul s₀).add (size_bound n j s sizeY t)
  exact ⟨y,i,j₁,e.trans (Nat.cast_le.mpr b₀)⟩

end WilliamsSSE.Paper.Elimination
end
