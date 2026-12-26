import Paper.PhaseBright

/-! # Clearing denominators of arbitrary rational loops -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Matrix Finset Williams.PositiveDelay WilliamsSSE.Filtered
open _root_.WilliamsSSE.Paper.Oscillation Perron
variable {J : Type} [Fintype J] [DecidableEq J] {k q n : ℕ}
  {B : Matrix J J ℕ} {U V : Matrix J J ℝ} {w a : J → ℝ} {r : ℝ} {j : J}
variable [PartialOrder P] [DecidableEq P] {l : J → P}
  {X Y : Matrix J J ℚ} {C Z : Matrix J J ℤ}

theorem denominator (X : Matrix J J ℚ) : ∃ (d : ℕ) (Z : Matrix J J ℤ),
    0<d ∧ up Z=(d:ℚ) • X := by
  let f := fun p : J × J => (X p.1 p.2).den
  let d := ∏ p, f p
  have k : 0<d := Finset.prod_pos fun i _ => Rat.den_pos _
  have t (i j : J) : ∃ z : ℤ, (z:ℚ)=d*X i j := by
    obtain ⟨n,b⟩ := Finset.dvd_prod_of_mem f (mem_univ (i,j))
    change d=(X i j).den*n at b
    refine ⟨(X i j).num*(n:ℤ),?_⟩
    have u := Rat.num_div_den (X i j)
    have l : (↑(X i j).num:ℚ)=X i j*(X i j).den :=
      (div_eq_iff (by exact_mod_cast (X i j).den_ne_zero)).mp u
    rw [b,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,l]
    ring
  choose Z r using t
  exact ⟨d,Matrix.of Z,k,Matrix.ext r⟩

omit [DecidableEq P] in
theorem integral_lift (h : Supported l X) (u : up C*X=X*up C) :
    ∃ (d : ℕ) (Z : Matrix J J ℤ), 0<d ∧ up Z=(d:ℚ) • X ∧ Allowed l l Z ∧ C*Z=Z*C := by
  obtain ⟨d,Z,k,e⟩ := denominator X
  refine ⟨d,Z,k,e,?_,?_⟩
  · intro i j v
    apply Int.cast_injective (α:=ℚ)
    change up Z i j=(↑(0:ℤ):ℚ)
    rw [e,Matrix.smul_apply,h i j v,smul_zero,Int.cast_zero]
  · apply up_injective
    rw [map_mul,map_mul,e,mul_smul_comm,smul_mul_assoc,u]

end WilliamsSSE.Paper.PhaseColor
end
