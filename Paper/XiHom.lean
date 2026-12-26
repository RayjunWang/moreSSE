import Paper.XiValue

/-! # The localized unit character of the scalar action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {R K : Type} [CommRing R] [Field K]
  {n m k N i j : ℕ} {a b c d : K} {v w : SG.Vector N}

variable [NumberField K]

open Classical in
def xi (N : ℕ) (a b : K) : SG.Vector N :=
  if p : IsIntegral ℤ a ∧ Allowed a b then p.2.choose_spec.value p.1 N else 0

theorem xi_delayed (h : IsIntegral ℤ a) (p : Allowed a b) (N : ℕ) :
    Delayed (action a p.ne) N (xi N a b) := by
  rw [xi,dif_pos (And.intro h p)]
  exact p.choose_spec.delayed h N

theorem xi_eq (hn : 0 < N) (h : IsIntegral ℤ a) (p : Clears a b i) :
    xi N a b=p.value h N :=
  Delayed.unique hn (xi_delayed h ⟨i,p⟩ N) (p.delayed h N)

theorem xi_mul (hn : 0 < N) (h : IsIntegral ℤ a) (p : Allowed a b)
    (q : Allowed a c) : xi N a (b*c)=xi N a b + xi N a c := by
  obtain ⟨i,u⟩ := p
  obtain ⟨j,w⟩ := q
  rw [xi_eq hn h (u.mul w),xi_eq hn h u,xi_eq hn h w]
  exact u.value_mul w h N

theorem xi_one (hn : 0 < N) (h : IsIntegral ℤ a) : xi N a 1=0 :=
  (xi_delayed h (Allowed.one a) N).identity hn (map_one (Algebra.lmul ℤ K))

def unitCharacter (hn : 0 < N) (h : IsIntegral ℤ a) :
    unitGroup a →* Multiplicative (SG.Vector N) where
  toFun b := Multiplicative.ofAdd (xi N a b.val.val)
  map_one' := congrArg Multiplicative.ofAdd (xi_one hn h)
  map_mul' b c := congrArg Multiplicative.ofAdd (xi_mul hn h b.property c.property)

theorem xi_pow (hn : 0 < N) (h : IsIntegral ℤ a) (p : Allowed a b) (i : ℕ) :
    Allowed a (b^i) ∧ xi N a (b^i)= i • xi N a b := by
  induction i with
  | zero => rw [pow_zero,zero_smul,xi_one hn h];exact ⟨Allowed.one a,rfl⟩
  | succ i ih =>
    rw [pow_succ,xi_mul hn h ih.1 p,ih.2,succ_nsmul]
    exact ⟨ih.1.mul p,rfl⟩

omit [NumberField K] in
theorem Allowed.time (z : a≠0) (h : IsIntegral ℤ a) : Allowed a a :=
  ⟨1,z,by rw [pow_one];exact h.mul h,by rw [pow_one,mul_inv_cancel₀ z];exact isIntegral_one⟩

theorem Allowed.negative (a : K) : Allowed a (-1) := by
  have h : IsIntegral ℤ (-1:K) := isIntegral_one.neg
  exact ⟨0,neg_ne_zero.mpr one_ne_zero,by simpa using h,by simpa using h⟩

end WilliamsSSE.Paper.LatticeCharacter
end
