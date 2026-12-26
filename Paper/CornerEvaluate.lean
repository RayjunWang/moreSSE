import Paper.CornerBasic

/-! # Linear intertwiners are right multiplications, including for nonunital corners -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}

def linear (φ : part e →ₗ[ℚ] part f) (a : E) :=
  (rep f a).comp φ = φ.comp (rep e a)

theorem extend (φ : part e →ₗ[ℚ] part f) (h : ∀ i, linear φ (o i)) :
    ∀ a, linear φ a := by
  intro a
  rw [← o.sum_repr a]
  unfold linear
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,map_sum,map_sum,LinearMap.sum_apply,
    LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
  exact congrArg (fun y => o.repr a i • y) (LinearMap.congr_fun (h i) x)

theorem evaluate (φ : part e →ₗ[ℚ] part f) (u : e*e=e) (h : ∀ a, linear φ a) :
    ∃ x, ∃ p : Arrow e f x, act p = φ := by
  have eq (a : E) : a * (φ (base u)).val = (φ (rep e a (base u))).val :=
    congrArg Subtype.val (LinearMap.congr_fun (h a) (base u))
  have fixed : rep e e (base u) = base u := Subtype.ext u
  let p : Arrow e f (φ (base u)).val := ⟨by rw [eq,fixed], (φ (base u)).property⟩
  refine ⟨_,p,LinearMap.ext fun v => Subtype.ext ?_⟩
  have g : rep e v.val (base u) = v := Subtype.ext v.property
  exact (eq v.val).trans (by rw [g])

theorem unique (u : e*e=e) {p : Arrow e f x} {q : Arrow e f y} (h : act p = act q) : x=y := by
  have j : e*x=e*y := congrArg Subtype.val (LinearMap.congr_fun h (base u))
  exact p.src.symm.trans (j.trans q.src)

end WilliamsSSE.Paper.Corner
end
