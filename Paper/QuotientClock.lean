import Paper.QuotientRadical

/-! # Central time, its scalar multiple and the trace quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open WilliamsSSE.Lattice WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Algebra ℚ E] [Ring F] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →ₐ[ℚ] F} {I : Ideal E}
  {s m r b n h u H v B i j ℓ : ℕ} {o : Basis (Fin s) ℚ E} {o' : Basis (Fin n) ℚ F}
  {a : Gauge E} {g : Gauge F} {D : Fin s → Dual ℚ F} {x y : E}

variable {d q : ℕ} {z : E}

theorem project_clock (w : ∀ x, Commute z x) (v : ∃ y, y*z=1) (t : z ∈ Λ)
    (e : ∀ x, x ∈ I ↔ π x=0) (k : I^(s+1)=⊥) :
    Corner.Reduction Λ (imageRing Λ π) π.toRingHom z (s+1) := by
  refine ⟨t,w,v,fun x h => ⟨x,h,rfl⟩,fun _ h => h,?_,Nat.succ_pos _⟩
  intro x h
  have u := Ideal.pow_mem_pow ((e x).mpr h) (s+1)
  rw [k] at u
  exact u

theorem project_data [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    (t : Reduction π 1 (regular E)) (r : Reduced Λ π I o o' h)
    (u : ∀ x, Commute z x) (v : z ∈ Λ) (k : 0<d)
    (l : ∃ x ∈ Λ, z*x=d^q • (1:E)) :
    Corner.Input (imageRing Λ π) (π z) o' d (2^qTableBits s n h) := by
  refine ⟨fun _ g => t.perfect g,⟨z,v,rfl⟩,?_,k,r.product,?_⟩
  · intro y
    obtain ⟨b,rfl⟩ := t.onto y
    exact (u b).map π
  · obtain ⟨x,hx,a⟩ := l
    refine ⟨q,π x,⟨x,hx,rfl⟩,?_⟩
    rw [← map_mul,a,map_nsmul,map_one,Nat.cast_smul_eq_nsmul]

end WilliamsSSE.Paper.StableOrder
end
