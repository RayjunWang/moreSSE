import Paper.XiCyclic
import Paper.XiSpecial
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # The companion matrix in a cyclic basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {K M H : Type} [Field K] [AddCommGroup M] [AddCommGroup H]
  {n m k N : ℕ} {v : SG.Vector N} {s : System M k} {r : System H k}
variable [Module K M] {u : End K M} {E : Type} [Field E] [Algebra K E]

open NumberField

theorem transfer_power (b : PowerBasis K E) (e : E ≃ₗ[K] M)
    (r : ∀ x, e (b.gen*x)=u (e x)) :
    LinearMap.toMatrix (b.basis.map e) (b.basis.map e) u =
      Algebra.leftMulMatrix b.basis b.gen := by
  rw [Algebra.leftMulMatrix_apply]
  ext i j
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.map_apply,← r]
  change b.basis.repr (e.symm (e (b.gen*b.basis j))) i=b.basis.repr (b.gen*b.basis j) i
  rw [LinearEquiv.symm_apply_apply]

theorem advance {n : ℕ} (j : Fin n) (h : j.val+1<n) : (finRotate n j).val=j.val+1 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨j,l⟩ := j
    exact congrArg Fin.val (finRotate_of_lt (show j<n from Nat.lt_of_succ_lt_succ h))

theorem companion_almost (h : 0<n) (C : Matrix (Fin n) (Fin n) K)
    (p : ∀ i j : Fin n, j.val+1≠n →
      C i j=if i.val=j.val+1 then 1 else 0) :
    ∃ x : Fin n, Almost C (finRotate n) x := by
  let x : Fin n := ⟨n-1,by omega⟩
  refine ⟨x,?_⟩
  intro j e i
  have l : j.val+1<n := by
    have t : j.val≠n-1 := fun w => e (Fin.ext w)
    omega
  rw [p i j l.ne]
  have q : (finRotate n) j=i ↔ i.val=j.val+1 := by
    rw [← Fin.val_inj,advance j l,eq_comm]
  simp only [q]

theorem based_of_integral {p : Basis (Fin n) K M}
    (m : ∀ i j, IsIntegral ℤ (LinearMap.toMatrix p p u i j))
    {σ : Equiv.Perm (Fin n)} {x : Fin n}
    (h : Almost (LinearMap.toMatrix p p u) σ x) : Based u := by
  let X := Matrix.of fun i j => integer (m i j)
  refine ⟨n,p,X,σ,x,?_,?_⟩
  · ext i j
    rfl
  intro j f i
  apply RingOfIntegers.ext
  change LinearMap.toMatrix p p u i j =
    algebraMap (𝓞 K) K (if σ j=i then 1 else 0)
  rw [h j f i]
  split <;> simp

end WilliamsSSE.Paper.LatticeCharacter
end
