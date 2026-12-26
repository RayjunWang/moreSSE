import Paper.PerronSample

/-! # Integer representatives of a positive multiple of the left Perron row -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}
  {D : ℕ} {u : ℤ} {y' : I → ℤ}

def gain (A : Matrix I I ℕ) (r : ℝ) := (system (realM A) r).det^2

def weighted (A : Matrix I I ℕ) (u : ℤ) (h : ℕ) (j : I) :=
  (sample A u h).det * ((sample A u h).updateCol j (fun _ => h)).det

def rowHeight (d D m : ℕ) := (d+2)*coHeight d D m*coHeight d D m

theorem gain_pos (p : Normal A r w x i) (s : ∀ i j, 0 < (A^q) i j) : 0 < gain A r := by
  have ne : Nonempty I := ⟨i⟩
  exact sq_pos_of_ne_zero ((isUnit_iff_isUnit_det _).mp
    (system_unit p.weight p.pos p.eigen (positive_return s))).ne_zero

theorem approx_weight (p : Normal A r w x i) (g : Approx (line x) h D r u 1 D)
    (v : ∀ i j, A i j ≤ m) (j : I) :
    Approx (line x) h D (gain A r * w j : ℝ) (weighted A u h j)
      (2*Fintype.card I) (rowHeight (Fintype.card I) D m) := by
  rw [weighted,gain,sq,mul_assoc,Complex.ofReal_mul,two_mul]
  exact (approx_det g v).mul (approx_cofactor p g v j)

def dotHeight (d D m n : ℕ) := d*((d+2)*rowHeight d D m*n)

theorem approx_dot (p : Normal A r w x i) (g : Approx (line x) h D r u 1 D)
    (v : ∀ i j, A i j ≤ m) (c : ∀ j, (y' j).natAbs ≤ n) :
    Approx (line x) h D (gain A r * (w ⬝ᵥ (fun j => (y' j:ℝ))) : ℝ)
      (weighted A u h ⬝ᵥ y') (2*Fintype.card I) (dotHeight (Fintype.card I) D m n) := by
  rw [dotProduct,dotProduct,Finset.mul_sum,Complex.ofReal_sum]
  apply Approx.total g.pos
  intro j
  rw [← mul_assoc,Complex.ofReal_mul,Complex.ofReal_intCast]
  simpa only [pow_zero,mul_one,add_zero] using
    (approx_weight p g v j).mul (Approx.integer (line x) D 0 (y' j) g.pos (c j))

end WilliamsSSE.Paper.PerronTest
end
