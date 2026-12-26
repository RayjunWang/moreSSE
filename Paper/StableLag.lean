import Paper.StableObserve

/-! # A polynomial-bit lag from a nonnegative filtered pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
open Matrix Williams.Components Williams.PositiveDelay WilliamsSSE.Filtered Corner
variable {J K Z : Type} [Fintype J] [LinearOrder J] [Fintype K] [DecidableEq K]
  [PartialOrder Z] [Fintype Z] [DecidableEq Z] {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l : J → Z} {r : K → Z}
  {a : Linear.Frame A l q} {b : Linear.Frame D r q}
  {X : Matrix J K ℤ} {Y : Matrix K J ℤ}

variable {η t₁ : ℕ}

def rawBits (d j m s s₀ n₀ η t₁ : ℕ) :=
  logicalBits d j m s s₀ n₀ (tableBits d s η) (idBits d s η) (minorBits d η) η
    (readBits d s η) t₁ (d*d+1)

theorem rational_lag (a : Linear.Frame A l q) (b : Linear.Frame D r q)
    (pq : 0<q) (q₁ : Forms.Fits q t₁) (v : ∀ i j, A i j≤2^η) (w : ∀ i j, D i j≤2^η)
    (h : Linear.Pair A D l r q X Y k) (k₁ : Good X) (k₂ : Good Y) (ra : Recurrent A) :
    let d := Fintype.card (J ⊕ K)
    ∃ s s₀ n₀ N U V, s≤d*d ∧ n₀≤s₀ ∧ s₀≤s ∧ 0<N ∧
      Forms.Fits N (rawBits d (Fintype.card J) (Fintype.card Z) s s₀ n₀ η t₁) ∧
      Lag A D U V N ∧ (Linear.Lifts A D X → Realizes A D U) := by
  intro d
  let B := diagPair A D
  let L := Sum.elim l r
  let s := finrank ℚ (algebra B L)
  have y : Linear.Height B (2^η) := block_bound (scaled_input v) (scaled_input w)
  obtain ⟨P,p⟩ := choose_projection (block_time a b)
  obtain ⟨m,g,g',⟨R,t,j⟩,u⟩ := p.bounds pq y
  obtain ⟨o,o'⟩ := sized_basis p g g' t j y (m:=s) rfl
  have obs := o'.observe (combined_int A D) y
  have q₂ : Forms.Fits (length (J ⊕ K)) (d*d+1) := Forms.count _
  refine ⟨s,?_⟩
  have ds : s ≤ d*d := dim B L
  obtain ⟨s₀,n₀,N,U,V,z⟩ := Projection.comparison (i:=embed B L) (P:=P) (n:=d*d)
    (ι:=marks B L) a b p record (s:=s) rfl o'.table g g' u o'.endpoints pq q₁ q₂
    obs (visible P) h k₁ k₂ ra
  exact ⟨s₀,n₀,N,U,V,ds,z⟩

end WilliamsSSE.Paper.StableOrder
end
