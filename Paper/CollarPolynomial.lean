import Paper.CollarFree

/-! # From a single monomial to an arbitrary polynomial of high order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Delay WilliamsSSE.Calm WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {H d N : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
variable {E F : Block I} {p : ℤ → Block I} {x y z : ℤ}
open Elementary Filter
variable {P Q : Matrix I I Z} {g f : I → M} {w k : ℕ}
open Williams.Restriction.Truncation

theorem scaled (π : Projection F) (e : F*E=E) (t : E*F=0) (u : N < d) (x : ℤ) :
    Fold N (1 + (X^d * C x : Z) • cm E) := by
  have a : F*(x • E)=x • E := by rw [Matrix.mul_smul,e]
  have b : (x • E)*F=0 := by rw [Matrix.smul_mul,t,smul_zero]
  have z := Fold.mono π a b d u
  have v : cm (x • E)=(C x:Z) • cm E := by
    apply Matrix.ext
    intro i j
    change C (x • E i j) = (C x:Z) * C (E i j)
    rw [zsmul_eq_mul,Int.cast_id,map_mul]
  rwa [Delay.factor,high,v,← mul_smul] at z

theorem polynomial (π : Projection F) (e : F*E=E) (t : E*F=0) (h : N < k) (g : Z) :
    Fold N (1 + ((X:Z)^k * g) • cm E) := by
  induction g using Polynomial.induction_on' with
  | add f g a b =>
    have w : cm E * cm E=(0:Matrix I I Z) := by
      rw [← cm_mul,nil e t]
      ext i j : 2
      simp [cm]
    have r := a.join b
    rw [add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,w,smul_zero,
      smul_zero,add_zero,add_assoc,add_comm (_ • _),← add_smul,← mul_add] at r
    exact r
  | monomial d z =>
    rw [← C_mul_X_pow_eq_monomial,mul_comm (C z),← mul_assoc,← pow_add]
    exact scaled π e t (by omega) _

theorem free (π : Projection F) (e : F*E=E) (t : E*F=0) (h : N < k) {b : Z}
    (w : reduce k b=0) : Fold N (1+b • cm E) := by
  obtain ⟨g,rfl⟩ := Phase.divisible w
  exact polynomial π e t h g


end WilliamsSSE.Paper.Collar
end
