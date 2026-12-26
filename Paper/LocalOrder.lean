import Paper.LocalExact

/-! # Deriving the time data for an order from a scalar multiple of the identity -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}
open WilliamsSSE.Order
variable {s g : ℕ} {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {o : Basis (Fin s) ℚ E} {z y : E}

def coeff (o : Basis (Fin s) ℚ E) (z : E) : Option (Fin s) → ℤ
  | none => 0
  | some i => ⌊o.repr z i⌋

theorem write (m : Integral Λ.toAddSubgroup o) (u : z ∈ Λ) (ρ : E →ₐ[ℚ] Endo V) :
    ρ z = ∑ i, coeff o z i • marked o 1 ρ i := by
  rw [Fintype.sum_option,coeff,zero_smul,zero_add]
  calc
    _ = ρ (∑ i, o.repr z i • o i) := by rw [o.sum_repr]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨v,p⟩ := m.2 z u i
      rw [marked,coeff,p,Int.floor_intCast,Int.cast_smul_eq_zsmul,map_zsmul]

theorem timer (m : Integral Λ.toAddSubgroup o) (u : z ∈ Λ) (v : y ∈ Λ)
    (a : ∀ x, Commute z x) (p : 0 < d) (q : z*y=((d^k:ℕ):ℚ) • (1:E))
    (ρ : E →ₐ[ℚ] Endo V) : Timer (marked o 1 ρ) (ρ z) (coeff o z) d := by
  refine ⟨p,write m u ρ,?_,k,?_⟩
  · have l (x : E) (r : V) : ρ z (ρ x r) = ρ x (ρ z r) := by
      change (ρ z * ρ x) r = (ρ x * ρ z) r
      rw [← map_mul,← map_mul,(a x).eq]
    rintro (_|i) x
    · exact l 1 x
    · exact l (o i) x
  intro L t x h
  refine ⟨ρ y x,?_,?_⟩
  · rw [write m v ρ,LinearMap.sum_apply]
    exact L.sum_mem fun i _ => L.zsmul_mem (t i x h) _
  change (ρ z * ρ y) x = _
  rw [← map_mul,q,map_smul,map_one,LinearMap.smul_apply,Module.End.one_apply]

theorem localized (p : Perfect E) (m : Integral Λ.toAddSubgroup o) (w : ProductBound o g)
    (u : z ∈ Λ) (v : y ∈ Λ) (a : ∀ x, Commute z x)
    (l : 0 < d) (q : z*y=((d^k:ℕ):ℚ) • (1:E)) (ρ : E →ₐ[ℚ] Endo V)
    {X : Tuple (Option (Fin s)) n} (x : Represents (marked o 1 ρ) b X) :
    Captured (coeff o z) d (limit s n g) X := by
  let : FiniteDimensional ℚ V := Module.Finite.of_basis b
  have e : finrank ℚ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have r : Control (marked o 1 ρ) (ρ z) (coeff o z) d (work s g) (limit s n g) :=
    ⟨timer m u v a l q ρ,order_action ρ w,order_splits e p ρ m w,Forms.enough e s g⟩
  intro Y H h j
  exact r.captured x h j

end WilliamsSSE.Paper.Local
end
