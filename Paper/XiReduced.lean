import Paper.XiSign

/-! # One exceptional column following a permutation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}
open Matrix
variable {C D : Matrix ι ι R}

def Almost (C : Matrix ι ι R) (σ : Equiv.Perm ι) (x : ι) :=
  ∀ j, j≠x → ∀ i, C i j=if σ j=i then 1 else 0

theorem Almost.reduce {σ : Equiv.Perm ι} {x : ι} (h : Almost C σ x) :
    Off (σ.permMatrix R*C) x := by
  intro j e i
  rw [Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,submatrix_apply]
  change C (σ i) j=_
  rw [h j e,one_apply]
  simp [eq_comm]

theorem undo (C : Matrix ι ι R) (σ : Equiv.Perm ι) :
    (σ⁻¹).permMatrix R*(σ.permMatrix R*C)=C := by
  rw [← Matrix.mul_assoc,← permMatrix_mul,mul_inv_cancel,permMatrix_one,Matrix.one_mul]

theorem Reflects.almost [NumberField K] {X : Matrix ι ι (𝓞 K)}
    {σ : Equiv.Perm ι} {x : ι} (hn : 0<N) (z : (a:K)≠0)
    (t : X.det*b=a^k) (p : Almost X σ x) : Reflects N a X := by
  have u : (σ.permMatrix (𝓞 K)*X).det * ((σ⁻¹).permMatrix (𝓞 K)).det * b = a^k := by
    rw [mul_comm _ ((σ⁻¹).permMatrix (𝓞 K)).det,← det_mul,undo,t]
  rw [mul_assoc] at u
  have r := Reflects.column hn z u p.reduce
  have e := (Reflects.permutation hn z σ⁻¹).mul hn z r
  rwa [undo] at e

end WilliamsSSE.Paper.LatticeCharacter
end
