import Paper.CornerAtLag

/-! # Tracking the phase signs together with a continuation action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
open Matrix Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K P₀ : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [PartialOrder P₀]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l₁ : J → P₀} {l₂ : K → P₀}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ} {η θ q c : ℕ}
variable {a : Linear.Frame A l₁ q} {b : Linear.Frame D l₂ q}
  {X Y : blocks A D l₁ l₂}
variable {S : Type} [AddCommGroup S] {τ σ : F → S} {G : Type}

def Pair.push (π : E →+* F) (p : Pair Λ z e f) : Fraction (π e) (π f) where
  forward := π p.forward
  back := π p.back
  src := arrow _ p.src
  dst := arrow _ p.dst
  left := by rw [← map_mul,p.left]
  right := by rw [← map_mul,p.right]
  start := ⟨0,Subring.mem_top _⟩
  finish := ⟨0,Subring.mem_top _⟩

def translate (v : S) (p : Equiv.Perm G) : Equiv.Perm (S × G) where
  toFun x := (v+x.1,p x.2)
  invFun x := (x.1-v,p.symm x.2)
  left_inv x := by simp
  right_inv x := by simp

omit [Algebra ℚ E] in
theorem with_sign (t : Colors (π e) (π f) σ τ) (φ : Loop O →* Equiv.Perm G) (a : G) :
    ∃ γ : Loop O →* Equiv.Perm (S × G), ∀ x y : Pair Λ z e f, Same γ (0,a) x y →
      τ (π y.forward)=τ (π x.forward) ∧ Same φ a x y := by
  let F₀ (u : Loop O) := translate (σ (π u.val.forward)) (φ u)
  have h (u v : Loop O) : F₀ (u*v)=F₀ u*F₀ v := by
    have c : σ (π (u*v).val.forward)=σ (π u.val.forward)+σ (π v.val.forward) := by
      change σ (π (v.val.forward*u.val.forward))=_
      rw [map_mul]
      exact t.loop (u.val.push π) (v.val.push π)
    apply Equiv.ext;intro x
    simp only [F₀,c,Equiv.Perm.mul_apply,translate,Equiv.coe_fn_mk,map_mul,add_assoc]
  refine ⟨MonoidHom.mk' F₀ h,?_⟩
  rintro x y ⟨u,g,rfl⟩
  have q : (σ (π u.val.forward)+0,φ u a)=((0:S),a) := g
  have l : σ (π u.val.forward)=0 := by simpa using congrArg Prod.fst q
  refine ⟨?_,u,congrArg Prod.snd q,rfl⟩
  change τ (π (u.val.forward*x.forward))=_
  rw [map_mul]
  exact (t.move (x.push π) (u.val.push π)).trans (by change _ + σ (π u.val.forward)=_;rw [l,add_zero];rfl)

end WilliamsSSE.Paper.Corner
end
