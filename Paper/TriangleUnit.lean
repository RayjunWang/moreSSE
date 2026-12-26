import Paper.TriangleAny

/-! # Identifying a Dennis–Stein symbol with a torus commutator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem vr (u : Rˣ) : (u:R)*↑u⁻¹=1 := u.val_inv

theorem one_swap (ij : i ≠ j) (e : (1-b)*r=1) :
    root i j (-1:R)*root j i b =
      root j i (b*r)*H i j (1-b) r*root i j (-r) := by
  have v : (1-1*b)*r=1 := by rw [one_mul];exact e
  have g := any_pair ij v
  unfold Interchange at g
  rwa [one_mul,one_mul,Symbols.ds_one e,one_mul] at g

theorem by_torus (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : Rˣ) (e : (1-(u:R)*b)*r=1) :
    root i j (-(u:R))*root j i b =
      root j i (b*r)*MulAut.conj (tor i k u) (H i j (1-(u:R)*b) r)*root i j (-((u:R)*r)) := by
  let F := MulAut.conj (tor i k u)
  have l (x : R) : F (root i j x) = root i j ((u:R)*x) := by
    unfold F
    rw [MulAut.conj_apply,shift_left u ij ik jk,mul_inv_cancel_right]
  have w (x : R) : F (root j i x)=root j i (x*↑u⁻¹) := by
    unfold F
    rw [MulAut.conj_apply,shift_right u ij ik jk,mul_inv_cancel_right]
  have q := congrArg F (one_swap ij e)
  have a (x : R) : (u:R)*x*↑u⁻¹=x := by rw [mul_right_comm,vr u,one_mul]
  rw [map_mul,map_mul,map_mul,l,l,w,w,mul_neg_one,a, mul_assoc (u:R) b r,
    a,mul_neg] at q
  exact q

theorem as_bracket (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : Rˣ) (e : (1-(u:R)*b)*r=1) :
    bracket (tor i k u) (H i j (1-(u:R)*b) r) = ds (u:R) b r := by
  have w := any_pair ij e
  unfold Interchange at w
  rw [by_torus ij ik jk u e,← mul_assoc (ds _ _ _),← mul_assoc (ds _ _ _),
    (Symbols.central e (root j i _)).eq, mul_assoc (root j i _) (ds _ _ _),mul_right_cancel_iff,
    mul_left_cancel_iff] at w
  apply bracket_eq
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at w
  rwa [← mul_assoc (ds _ _ _)]

def brace (u v : Rˣ) := ds (u:R) ((1-(v:R))*↑u⁻¹) (↑v⁻¹)

theorem to_factor (u : Rˣ) (x : R) : 1-(u:R)*((1-x)*↑u⁻¹)=x := by
  rw [mul_left_comm,vr u,mul_one,sub_sub_cancel]

theorem common_first (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u v : Rˣ) :
    bracket (tor i j u) (tor i k v) = brace u v := by
  have g := as_bracket ik ij jk.symm u
    (show (1-(u:R)*((1-(v:R))*↑u⁻¹))*(↑v⁻¹)=1 by rw [to_factor,vr v])
  rw [to_factor] at g
  exact g

end WilliamsSSE.Paper.TriangleSymbol
end
