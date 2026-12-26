import Paper.PerronBisect

/-! # A joint error and algebraic height estimate for integer evaluation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}

def decode (u : ℤ) (h e : ℕ) : ℂ := (u:ℂ)/(h:ℂ)^e

/-- The integral value u approximates the real algebraic number z at scale
h^e. D is fixed throughout a computation and m is a bound on the
eigenline representation, the absolute values and the error multiplier. -/
structure Approx (x : I → ℂ) (h D : ℕ) (z : ℂ) (u : ℤ) (e m : ℕ) : Prop where
  pos : 0 < h
  alg : Rep x z m
  real : z.im = 0
  exact_size : ‖z‖ ≤ m
  approx_size : ‖decode u h e‖ ≤ m
  error : ‖decode u h e - z‖ * h ≤ (D:ℝ) * m

theorem Approx.up (p : Approx x h D z u e m) (b : m ≤ n) : Approx x h D z u e n :=
  ⟨p.pos,p.alg.up b,p.real,p.exact_size.trans (by exact_mod_cast b),
   p.approx_size.trans (by exact_mod_cast b),p.error.trans
     (mul_le_mul_of_nonneg_left (by exact_mod_cast b) (by positivity))⟩

theorem Approx.integer (x : I → ℂ) (D e : ℕ) (u : ℤ) (a : 0 < h) (s : u.natAbs ≤ m) :
    Approx x h D u (u*h^e) e m := by
  have q : ‖(u:ℂ)‖ ≤ m := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |u| ≤ (m:ℤ) by simpa using Int.ofNat_le.mpr s)
  have f : decode (u*h^e) h e = u := by
    simp only [decode,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr a.ne'))
  refine ⟨a,Rep.integer _ _ s,by simp,q,by rw [f];exact q,?_⟩
  rw [f,sub_self,norm_zero,zero_mul]
  positivity

theorem Approx.zero (x : I → ℂ) (D e m : ℕ) (a : 0 < h) : Approx x h D 0 0 e m := by
  simpa using integer x D e 0 (m:=m) a (by simp)

theorem Approx.one (x : I → ℂ) (D e : ℕ) (a : 0 < h) : Approx x h D 1 (h^e) e 1 := by
  simpa using integer x D e 1 (m:=1) a (by decide)

theorem Approx.rescale (p : Approx x h D z u e m) (f : ℕ) :
    Approx x h D z (u*h^f) (e+f) m := by
  have b := p.pos
  have s : decode (u*h^f) h (e+f) = decode u h e := by
    simp only [decode,Int.cast_mul,Int.cast_pow,Int.cast_natCast,pow_add]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr b.ne'))
  exact ⟨p.pos,p.alg,p.real,p.exact_size,by rw [s];exact p.approx_size,by rw [s];exact p.error⟩

end WilliamsSSE.Paper.PerronTest
end
