import Paper.SymbolProduct
import Paper.SymbolOne

/-! # The interchange at any ordered pair of indices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type*} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem Interchange.left (e : (1-a*b)*r=1) (u : Interchange i j a b r)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) : Interchange k j a b r :=
  transfer e (swap k i 1 1) u (swap_first ki kj ij) (swap_second ki kj ij)

theorem Interchange.right (e : (1-a*b)*r=1) (u : Interchange i j a b r)
    (ij : i ≠ j) (kj : k ≠ j) (ik : i ≠ k) : Interchange i k a b r :=
  transfer e (swap k j 1 1) u (swap_second kj ik.symm ij.symm) (swap_first kj ik.symm ij.symm)

theorem any_pair (ij : i ≠ j) (e : (1-a*b)*r=1) : Interchange i j a b r := by
  let k := i+j+2
  have a0 : k ≠ 0 := by unfold k;omega
  have a1 : k ≠ 1 := by unfold k;omega
  have ai : k ≠ i := by unfold k;omega
  have aj : k ≠ j := by unfold k;omega
  have g := (primary e).left e n01 a0 a1
  by_cases q : j=1
  · subst j;exact g.left e a1 ai.symm ij
  exact (g.right e a1 q aj).left e aj ai.symm ij

def tor (i j : ℕ) (u : Rˣ) := H i j (u:R) (↑u⁻¹)

theorem shift_left (u : Rˣ) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : R) :
    tor i k u * root i j a = root i j (u*a) * tor i k u := by
  simpa [tor,weight,ij.symm,jk] using torus_shift ik ij u.val_inv a

theorem shift_right (u : Rˣ) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : R) :
    tor i k u * root j i a = root j i (a*↑u⁻¹) * tor i k u := by
  simpa [tor,weight,ij.symm,jk] using torus_shift ik ij.symm u.val_inv a

theorem shift_swap (u : Rˣ) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a b : R) :
    tor i k u * swap i j a b = swap i j (u*a) (b*↑u⁻¹) * tor i k u := by
  rw [swap,swap,← mul_assoc,← mul_assoc,shift_left u ij ik jk,
    mul_assoc _ (tor _ _ _),shift_right u ij ik jk,neg_mul]
  simp only [assoc,shift_left u ij ik jk]

end WilliamsSSE.Paper.TriangleSymbol
end
