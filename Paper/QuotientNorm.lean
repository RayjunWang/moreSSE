import Paper.QuotientSensors

/-! # Bounds on images and a discrete norm on the image lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open WilliamsSSE.Lattice WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Algebra ℚ E] [Ring F] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →ₐ[ℚ] F} {I : Ideal E}
  {s m r b n h u H v B i j ℓ : ℕ} {o : Basis (Fin s) ℚ E} {o' : Basis (Fin n) ℚ F}
  {a : Gauge E} {g : Gauge F} {D : Fin s → Dual ℚ F} {x y : E}

variable {M : ℕ}

abbrev imageRing (Λ : Subring E) (π : E →ₐ[ℚ] F) := Λ.map π.toRingHom

theorem image_height (p : Peak g D) (w : Equations Λ.toAddSubgroup a M (pullTests D π))
    (x : E) : g (π x) ≤ M*a x :=
  p.le (mul_nonneg (Nat.cast_nonneg _) (a.nonneg x)) (fun i => w.bound i x)

theorem image_norm (p : Peak g D) (w : Equations Λ.toAddSubgroup a M (pullTests D π)) :
    discrete (imageRing Λ π).toAddSubgroup g := by
  apply p.regular
  rintro _ ⟨x,hx,rfl⟩ i
  exact w.integral i x hx

theorem image_span (p : Peak g D) (w : Equations Λ.toAddSubgroup a M (pullTests D π))
    (f : Function.Surjective π) (z : SmallBasis Λ.toAddSubgroup a (↑(1:ℕ):ℚ) o) :
    short (imageRing Λ π).toAddSubgroup g M=⊤ := by
  let K := short (imageRing Λ π).toAddSubgroup g M
  have l : ⊤ ≤ K.comap π.toLinearMap := by
    rw [← o.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have c := (image_height p w (o i)).trans
      (mul_le_mul_of_nonneg_left (z.small i) (Nat.cast_nonneg _))
    exact member ⟨o i,z.belongs i,rfl⟩ (by simpa using c)
  apply top_unique
  intro x _
  obtain ⟨u,rfl⟩ := f x
  exact l (Submodule.mem_top (x:=u))

theorem vanishes (p : Peak g D) (π : E →ₐ[ℚ] F) (x : E) :
    x ∈ LinearMap.ker π.toLinearMap ↔ ∀ i, pullTests D π i x=0 := by
  change π x=0 ↔ ∀ i, D i (π x)=0
  constructor
  · intro u i
    rw [u,map_zero]
  · intro u
    apply g.eq_zero
    exact le_antisymm (p.le le_rfl (fun i => by rw [u,abs_zero])) (g.nonneg _)

end WilliamsSSE.Paper.StableOrder
end
