import Paper.TriangleTorus

/-! # Moving an interchange to another ordered pair of indices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type*} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}

def Interchange (i j : ℕ) (a b r : R) :=
  root i j (-a)*root j i b =
    ds a b r * (root j i (b*r) * H i j (1-a*b) r * root i j (-(a*r)))

theorem primary (e : (1-a*b)*r=1) : Interchange 0 1 a b r := Symbols.interchange e

theorem transfer (e : (1-a*b)*r=1) (z : St R) (u : Interchange i j a b r)
    (v : ∀ t, z*root i j t=root k l t*z)
    (w : ∀ t, z*root j i t=root l k t*z) : Interchange k l a b r := by
  let g := MulAut.conj z
  have x (t : R) : g (root i j t)=root k l t := by
    unfold g
    rw [MulAut.conj_apply,v,mul_inv_cancel_right]
  have y (t : R) : g (root j i t)=root l k t := by
    unfold g
    rw [MulAut.conj_apply,w,mul_inv_cancel_right]
  have d : g (ds a b r) = ds a b r := by
    unfold g
    rw [MulAut.conj_apply,← (Symbols.central e z).eq,mul_inv_cancel_right]
  unfold Interchange at u ⊢
  simpa only [H,swap,map_mul,x,y,d] using congrArg g u

theorem second (e : (1-a*b)*r=1) : Interchange 0 2 a b r :=
  transfer e (swap 2 1 1 1) (primary e)
    (swap_second (by decide) (by decide) (by decide))
    (swap_first (by decide) (by decide) (by decide))

theorem third (e : (1-a*b)*r=1) : Interchange 2 1 a b r :=
  transfer e (swap 2 0 1 1) (primary e)
    (swap_first (by decide) (by decide) (by decide))
    (swap_second (by decide) (by decide) (by decide))

theorem join (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (e : f*r=1) :
    H k j f r * H i k f r = H i j f r := by
  have v : H k j f r * swap i k f r = swap i k 1 1 * H k j f r := by
    have u := torus_shift kj ki.symm e f
    have t := torus_shift kj ki e (-r)
    simp only [weight,if_neg ki.symm,if_neg ij,if_true,one_mul,e,
      mul_neg,mul_one] at u t
    rw [swap,swap,← mul_assoc,← mul_assoc,u,mul_assoc _ (H _ _ _ _),t,
      mul_assoc _ _ (root i k f),mul_assoc _ (H _ _ _ _),u]
    simp only [mul_assoc]
  change H k j f r * (swap i k f r * swap i k (-1) (-1))=_
  rw [← mul_assoc,v,swap_neg i k (1:R) 1]
  rw [H,H,← mul_assoc,swap_push ki.symm ij kj,mul_assoc _ (swap i k _ _),
    swap_push ki.symm ij kj]
  group

end WilliamsSSE.Paper.TriangleSymbol
end
