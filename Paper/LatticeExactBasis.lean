import Paper.LatticeSplit
import Paper.UpperAdd

/-! # The three matrices in a split integral basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}

variable {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T} {e : (M × T) ≃ₗ[ℤ] H}
  {A : End ℤ M} {B : End ℤ H} {C : End ℤ T}

theorem flags (a : ∀ x, e (x,0)=f x) (b : ∀ v, (e.symm v).2=g v)
    (p : Basis (Fin n) ℤ M) (q : Basis (Fin m) ℤ T) (r : (Fin n ⊕ Fin m) ≃ Fin l)
    (u : ∀ x, f (A x)=B (f x)) (v : ∀ y, g (B y)=C (g y)) :
    let z := ((p.prod q).map e).reindex r
    Upper.Flags r (B.toMatrix z z) (A.toMatrix p p) (C.toMatrix q q) := by
  let d := p.prod q
  let z := (d.map e).reindex r
  have entry (i j : Fin n ⊕ Fin m) :
      B.toMatrix z z (r i) (r j) = d.repr (e.symm (B (e (d j)))) i := by
    rw [LinearMap.toMatrix_apply,Basis.repr_reindex_apply,Basis.reindex_apply,
      r.symm_apply_apply,r.symm_apply_apply]
    rfl
  have left (j : Fin n) : e.symm (B (e (d (.inl j)))) = (A (p j),0) := by
    have s : d (.inl j)=(p j,0) := Prod.ext (p.prod_apply_inl_fst q j) (p.prod_apply_inl_snd q j)
    rw [s,a,← u,← a,e.symm_apply_apply]
  have right (j : Fin m) : (e.symm (B (e (d (.inr j))))).2=C (q j) := by
    rw [b,v,← b,e.symm_apply_apply]
    exact congrArg C (p.prod_apply_inr_snd q j)
  apply Upper.Flags.entry.mpr
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · rw [entry,left,LinearMap.toMatrix_apply]
    exact p.prod_repr_inl q _ _
  · rw [entry,LinearMap.toMatrix_apply,p.prod_repr_inr q,right]
  rw [entry,left,p.prod_repr_inr q]
  simp

end WilliamsSSE.Paper.LatticeCharacter
end
