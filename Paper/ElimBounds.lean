import Paper.ElimSolve

/-! # Integral values and absolute bounds for the simultaneous section -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Elimination
open WilliamsSSE.Lattice Module Matrix
open WilliamsSSE.Linear (Height)
variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] {L : AddSubgroup V}
  {a : Gauge V} {F : I → Dual ℚ V} {n h m u d k j r H t w : ℕ}
  {b : Basis (Fin n) ℚ V} {X : Matrix I (Fin n) ℤ} {Y : Matrix (Fin n) I ℤ}
  {W : Submodule ℚ V}

theorem section_integral (p : SmallBasis L a (h:ℚ) b) (f : Equations L a m F)
    {v : V} (g : v ∈ L) : sectionMap F b Y v ∈ L := by
  rw [apply_section]
  refine L.sum_mem (fun j _ => L.sum_mem fun i _ => ?_)
  obtain ⟨c,w⟩ := f.integral i v g
  rw [w,← Int.cast_mul,Int.cast_smul_eq_zsmul]
  exact L.zsmul_mem (p.belongs j) _

def size (n r h t w : ℕ) := n*(r*((t*w)*h))

theorem section_size (p : SmallBasis L a (h:ℚ) b)
    (q : Height Y t) {v : V} (g : ∀ i, |F i v|≤(w:ℚ)) :
    a (sectionMap F b Y v) ≤ (size n (Fintype.card I) h t w:ℚ) := by
  rw [apply_section]
  calc
    _ ≤ ∑ _j : Fin n, ∑ _i : I, ((t:ℚ)*w)*h := by
      refine (a.sum _ _).trans (Finset.sum_le_sum fun j _ =>
        (a.sum _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      rw [a.scale,abs_mul]
      have e : |(Y j i:ℚ)| ≤ t := by rw [← Int.cast_abs];exact_mod_cast q j i
      exact mul_le_mul (mul_le_mul e (g i) (abs_nonneg _) (by positivity)) (p.small j)
        (a.nonneg _) (by positivity)
    _ = _ := by simp [size]

end WilliamsSSE.Paper.Elimination
end
