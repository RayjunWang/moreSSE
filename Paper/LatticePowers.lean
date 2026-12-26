import Paper.LatticeSimple

/-! # Common integral powers for commuting automorphisms on a finite simple quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

variable {R : Type} [CommRing R] [Finite R] [IsDomain R]

theorem common_power {x y z : R} (hk : 0 < k) (q : x≠0) (w : y*z=x^k) :
    ∃ (u : R) (i j l : ℕ), j+l=i*k ∧ u^i=x ∧ u^j=y ∧ u^l=z := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.fieldOfDomain R
  have ny : y ≠ 0 := left_ne_zero_of_mul (w.symm ▸ pow_ne_zero k q)
  let X := Units.mk0 x q
  let Y := Units.mk0 y ny
  obtain ⟨b,h⟩ := IsCyclic.exists_monoid_generator (α:=Rˣ)
  obtain ⟨m,a⟩ := (Submonoid.mem_powers_iff X b).mp (h X)
  obtain ⟨n,d⟩ := (Submonoid.mem_powers_iff Y b).mp (h Y)
  let i := m + orderOf b * n
  have t : n ≤ i*k := by
    have e : n ≤ orderOf b * n := Nat.le_mul_of_pos_left n (orderOf_pos b)
    exact le_trans (by unfold i;omega : n ≤ i) (Nat.le_mul_of_pos_right i hk)
  have p : b^i=X := by rw [show i=m+orderOf b*n from rfl,pow_add,pow_mul,pow_orderOf_eq_one,
    one_pow,mul_one,a]
  have v : (b:R)^i=x := by rw [← Units.val_pow_eq_pow_val,p];rfl
  have r : (b:R)^n=y := by rw [← Units.val_pow_eq_pow_val,d];rfl
  refine ⟨b,i,n,i*k-n,Nat.add_sub_of_le t,v,r,?_⟩
  apply mul_left_cancel₀ ny
  rw [w,← r,← pow_add,Nat.add_sub_of_le t,pow_mul,v]

theorem powers_of_algebra (hk : 0 < k) (na : a.A≠0)
    (f : R →+* End ℤ M) (h : Function.Injective f)
    (x y z : R) (t : f x=a.A) (u : f y=a.U) (v : f z=a.V) :
    (∃ p : ℕ, p.Prime ∧ ∀ m : M, p • m=0) ∧
      ∃ (C : End ℤ M) (i j l : ℕ), j+l=i*k ∧ C^i=a.A ∧ C^j=a.U ∧ C^l=a.V := by
  have e : y*z=x^k := h (by rw [map_mul,map_pow,t,u,v,a.right])
  have d : x≠0 := fun r => na (t.symm.trans (by rw [r,map_zero]))
  obtain ⟨b,i,j,l,w,b₀,b₁,b₂⟩ := common_power hk d e
  refine ⟨⟨ringChar R,CharP.prime_ringChar R,?_⟩,f b,i,j,l,w,?_,?_,?_⟩
  · intro m
    have e : (ringChar R) • (1 : End ℤ M) = 0 := by
      rw [nsmul_one,← map_natCast f,CharP.cast_eq_zero R (ringChar R),map_zero]
    exact DFunLike.congr_fun e m
  · rw [← map_pow,b₀,t]
  · rw [← map_pow,b₁,u]
  rw [← map_pow,b₂,v]

end WilliamsSSE.Paper.LatticeCharacter
end
