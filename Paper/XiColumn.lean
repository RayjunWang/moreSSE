import Paper.XiAdjugate

/-! # Matrices with only one exceptional column -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}
open Matrix
variable {C D : Matrix ι ι R}

def Off (C : Matrix ι ι R) (x : ι) := ∀ j, j≠x → ∀ i, C i j=(1 : Matrix ι ι R) i j

variable {x : ι}

theorem Off.determinant (p : Off C x) : C.det=C x x := by
  have h : (1 : Matrix ι ι R).updateCol x (fun i => C i x)=C := by
    ext i j
    by_cases e : j=x
    · rw [e,updateCol_self]
    rw [updateCol_ne e,p j e]
  conv_lhs => rw [← h,← cramer_apply,cramer_one]
  rfl

theorem Off.fixed (p : Off C x) {v : ι → R} (e : v x=0) : operator C v=v := by
  have h : C *ᵥ v=(1 : Matrix ι ι R) *ᵥ v := by
    funext i
    rw [mulVec_apply_eq_sum,mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases u : j=x
    · rw [u,e,mul_zero,mul_zero]
    rw [p j u]
  exact h.trans (one_mulVec _)

theorem Off.row (p : Off C x) (v : ι → R) : operator C v x=C.det * v x := by
  rw [p.determinant,operator_apply,mulVec_apply_eq_sum,Finset.sum_eq_single x]
  · intro j _ e
    rw [p j e,Matrix.one_apply_ne (Ne.symm e),zero_mul]
  simp

theorem Reflects.column [NumberField K] {X : Matrix ι ι (𝓞 K)}
    (hn : 0<N) (z : (a:K)≠0) (h : X.det*b=a^k) (p : Off X x) :
    Reflects N a X := by
  refine ⟨⟨_,_,h⟩,?_⟩
  let f : (ι → 𝓞 K) →ₗ[ℤ] 𝓞 K := LinearMap.proj x
  exact column_rule (s:=integral_matrix h) (f:=f) hn
    (fun y => ⟨fun _ => y,rfl⟩) z h (fun v => clock_apply _ v x) p.row (fun _ e => p.fixed e)

end WilliamsSSE.Paper.LatticeCharacter
end
