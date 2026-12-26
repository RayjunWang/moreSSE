import Paper.DeliveryEmbedding

/-! # Observing all matrix entries from readable coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
  {s t r : X → ℕ} {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {b : ∀ x, Basis (Fin (t x)) ℚ (F x)}
  {z w e f : ∀ x, E x} {Λ : ∀ x, Subring (E x)} {Ω : ∀ x, Subring (F x)}
  {π : ∀ x, E x →+* F x}
open Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {J : X → Type} [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
  {d : X → ℕ} {ι : ∀ x, E x →ₗ[ℚ] Matrix (J x) (J x) ℚ}
  {W : ∀ x, Fin (s x) → Matrix (J x) (J x) ℤ}
  {C : ∀ x, Matrix (J x) (J x) ℤ}

theorem Recorded.scaled (g : Brief Γ (fun x => (d x:ℤ))) (p : ∀ x, 0 < d x)
    (h : Stored Γ C) {R : ∀ x, Matrix (J x) (J x) ℚ}
    (v : ∀ x, up (C x)=(d x:ℚ) • R x) : Recorded Γ R := by
  refine (Recorded.div h g (fun x => by exact_mod_cast (p x).ne')).congr ?_
  intro x
  change ((↑(d x):ℤ):ℚ)⁻¹ • up (C x)=_
  rw [Int.cast_natCast,v,inv_smul_smul₀ (by exact_mod_cast (p x).ne' : (d x:ℚ)≠0)]

theorem Model.entry (g : Model Γ o ι d W) (a : Y → X) (i : ∀ y, Fin (s (a y))) :
    Recorded (Γ.after a) (fun y => ι (a y) (o (a y) (i y))) := by
  have r : Stored (Γ.after a) (fun y => W (a y) (i y)) :=
    fun _ v j k => g.table (a ∘ v) (fun z => (j z,k z)) (fun z => i (v z))
  exact .scaled (.natural (g.scale.after a)) (fun _ => g.pos _) r fun y => g.eq _ (i y)

theorem Model.observe (g : Model Γ o ι d W) (s₀ : Short Γ s) (p : Coordinates Γ o z) :
    Recorded Γ (fun x => ι x (z x)) := by
  have e (x) : ι x (z x)=∑ i, (o x).repr (z x) i • ι x (o x i) := by
    simpa only [map_sum,map_smul] using (congrArg (ι x) ((o x).sum_repr (z x))).symm
  intro Y a i j
  simp only [e,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Ratio.sumFin (s₀.after a)
  intro Z v k
  exact (p (a ∘ v) k).mul ((g.entry (a ∘ v) k).get (fun y => i (v y)) (fun y => j (v y)))

end WilliamsSSE.Paper.Machine
end
