import Paper.MomentBorder

/-! # Sign of the finite limit, including the zero-order recurrence -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e a b d : ℕ} {z w : ℂ} {u v : ℤ}
open WilliamsSSE.Paper.Forms (Fits count oneBit twoBit)
variable {l N M K E B : ℕ}
variable {f : ℕ → ℝ} {v' : ℕ → ℤ} {r : ℂ} {s : ℤ}
  {Z W : Sq k} {P Q : Square k ℤ}

theorem ratio_sign (p : z.im = 0) (q : w.im = 0) :
    0 < (z*w).re ↔ 0 < (z/w).re := by
  rw [Complex.mul_re,Complex.div_re,p,q]
  by_cases a : w = 0
  · simp [a]
  have t := Complex.normSq_pos.mpr a
  simp only [zero_mul,sub_zero,zero_div,add_zero]
  rw [div_pos_iff_of_pos_right t]

def ratioTest (d D h e m k : ℕ) (s : ℤ) (v : ℕ → ℤ) :=
  isPositive h D (e*(k+1)+e*(k+1)) (multCost d (tableCost d (k+1) m))
    ((border v k v).det * (border v k (fun _ => s)).det)

def ratioBits (d N b : ℕ) := multBits d (tableBits d (N+1) b)

theorem Observed.ratio (p : Observed x h D N e m f r s v') (a : x ≠ 0) (g : k ≤ N)
    {c : Col k} (t : Least (diff f) c) (y : Fits m b)
    (q : Ready (Fintype.card I) D h (ratioBits (Fintype.card I) N b)) :
    ratioTest (Fintype.card I) D h e m k s v' = true ↔ 0 < (value f c).re := by
  have u := p.border_det g (y:=complexify f) (c:=v') (fun i _ => p.entry i (by omega))
  have d := p.border_det g (y:=fun _ => 1) (c:=fun _ => s) (fun _ _ => by
    rw [mul_one]
    exact p.scale)
  have j := (u.mul d).positive a (q _ (mult_bits _ (table_bits _ y (Nat.succ_le_succ g))))
  rw [ratioTest,multCost,j,ratio_sign u.real d.real,mul_div_mul_left _ _ (pow_ne_zero _ p.nz),
    t.limit_quotient]
  rfl

end WilliamsSSE.Paper.PerronTest
end
