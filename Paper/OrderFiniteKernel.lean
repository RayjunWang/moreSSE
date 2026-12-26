import Paper.OrderUnitLifts

/-! # Generating the image of the kernel in every finite group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →+* F} {h : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
variable [Algebra ℚ E] {s : ℕ} {o : Basis (Fin s) ℚ E} {I : Ideal E}
  {G : Type} [Group G] [Finite G] {A : Subgroup G}

theorem kernel (u : Forms.Integral Λ.toAddSubgroup o)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    {S : Set (Loop (whole a))} (l : Layers S I h)
    (σ : (ringAt a)ˣ →* G) (k : ∀ x ∈ S, σ (readUnit a x) ∈ A)
    (v : (ringAt a)ˣ) (t : down a b w v=1) : σ v ∈ A := by
  have O' : Object Ω (π z) (π 1) := by rw [map_one]; exact whole b
  have g : w.drop (whole a) O' (writeUnit a v) = 1 := by
    apply Loop.ext
    change π v.val.val = π 1
    rw [map_one,← down_val (b:=b) w,t]
    rfl
  have p := Corner.kernel_image u w i nil l (σ.comp (units a).toMonoidHom)
    (A:=A) (fun x hx => show σ ((readUnit a x)⁻¹) ∈ A from by
      rw [map_inv]; exact A.inv_mem (k x hx)) _ g
  change σ ((readUnit a (writeUnit a v))⁻¹) ∈ A at p
  simpa only [read_write,map_inv,Subgroup.inv_mem_iff] using p

def AllImages {R : Type} [Group R] (T : List R) :=
  ∀ {G : Type} [Group G] [Finite G] (σ : R →* G) (u : R),
    σ u ∈ Submonoid.closure {x | x ∈ T.map σ}

end WilliamsSSE.Paper.OrderLocalization
end
