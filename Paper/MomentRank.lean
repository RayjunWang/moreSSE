import Paper.MomentSamples

/-! # Recovering the recurrence order from integer observations -/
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

def rankTest (d D h N e m : ℕ) (v : ℕ → ℤ) :=
  ((range (N+1)).filter (fun k => nonzero h D (e*k) (tableCost d k m) (table v 0 k).det)).sup id

theorem Observed.rank (p : Observed x h D N e m f r s v') (a : x ≠ 0)
    (q : Ready (Fintype.card I) D h (tableBits (Fintype.card I) N b)) (t : Fits m b) :
    rankTest (Fintype.card I) D h N e m v' = scan (diff f) N := by
  classical
  unfold rankTest scan
  apply congrArg (fun s : Finset ℕ => s.sup id)
  apply filter_congr
  intro j hj
  have g := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [(p.minor g).nonzero_iff a (q _ (table_bits _ t g)),Matrix.det_smul]
  simp [p.nz]

theorem transfer_approx (a : 0 < h)
    (p : ∀ i j, Approx x h D (Z i j) (P i j) e m) (q : ∀ i j, Approx x h D (W i j) (Q i j) e m)
    (i j : Fin k) :
    Approx x h D ((W * Z.adjugate) i j) ((Q * P.adjugate) i j) (e*k)
      (detCost (Fintype.card I+2) k m) := by
  have g := Approx.cramer a (Z:=Zᵀ) (U:=Pᵀ) (fun u v => p v u)
    (b:=W i) (c:=Q i) (q i) j
  rw [cramer_eq_adjugate_mulVec,cramer_eq_adjugate_mulVec,← adjugate_transpose,
    ← adjugate_transpose,mulVec_transpose,mulVec_transpose,Fintype.card_fin] at g
  exact g

def advance (v : ℕ → ℤ) (k : ℕ) :=
  table v 1 k * (table v 0 k).adjugate

theorem cleared_companion (f : ℕ → ℝ) (k : ℕ) (r : ℂ) (g : (hankel (diff f) k).det ≠ 0) :
    (r • hankel (fun l => diff f (1+l)) k) * (r • hankel (diff f) k).adjugate =
      (r • hankel (diff f) k).det • companion (diff f) k := by
  let Z := hankel (diff f) k
  let W := hankel (fun l => diff f (1+l)) k
  have a : companion (diff f) k * (r • Z) = r • W := by
    change W * Z⁻¹ * (r • Z) = _
    rw [Matrix.mul_smul,Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g),Matrix.mul_one]
  change (r • W) * (r • Z).adjugate = _
  rw [← a,Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,Matrix.mul_one]

end WilliamsSSE.Paper.PerronTest
end
