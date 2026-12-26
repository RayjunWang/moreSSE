import Paper.LatticeTrivial

/-! # Unipotent stationary automorphisms have zero character -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}

theorem difference_intertwine (u : Carries a b f) (x : M) :
    f ((a.U-1) x)=(b.U-1) (f x) := by
  simp [u.up]

theorem nilpotent (hn : 0 < N) (k : ℕ) (n : ℕ) :
    ∀ {M : Type} [AddCommGroup M] [Module.IsTorsionFree ℤ M] {a : System M k}
      {v : SG.Vector N}, Delayed a N v → (a.U-1)^n=0 → v=0 := by
  induction n with
  | zero =>
    intro M _ _ a v p h
    rw [pow_zero] at h
    apply p.identity hn
    exact sub_eq_zero.mp (by rw [← one_mul (a.U-1),h,zero_mul])
  | succ n ih =>
    intro M _ _ a v p h
    let f := a.U-1
    have q : Carries a a f := difference a
    obtain ⟨x,y,r,s,e⟩ := p.split hn (image_sequence f) q.kernel.into q.to_image
    have u : q.kernel.rest.U=1 := by
      apply LinearMap.ext
      intro i
      apply Subtype.ext
      change a.U i.val=i.val
      exact sub_eq_zero.mp i.property
    have t : (q.range.rest.U-1)^n=0 := by
      apply LinearMap.ext
      intro j
      apply Subtype.ext
      have w := power_along (difference_intertwine q.range.into) n j
      rw [LinearMap.zero_apply]
      refine w.trans ?_
      obtain ⟨z,ez⟩ := j.property
      change ((a.U-1)^n) j.val=0
      rw [← ez]
      exact DFunLike.congr_fun ((pow_succ f n).symm.trans h) z
    rw [e,r.identity hn u,ih s t,zero_add]

theorem Delayed.unipotent [Module.IsTorsionFree ℤ M] (hn : 0 < N) (p : Delayed a N v)
    (h : IsNilpotent (a.U-1)) : v=0 := by
  obtain ⟨n,t⟩ := h
  exact nilpotent hn k n p t

end WilliamsSSE.Paper.LatticeCharacter
end
