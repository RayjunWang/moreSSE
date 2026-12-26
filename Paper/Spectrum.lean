import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The linear reciprocal characteristic polynomial

For an arbitrary finite square matrix over the naturals a linear
reciprocal characteristic polynomial forces the power at the dimension
to have all its two by two minors zero. No diagonalizability is assumed.
-/

set_option autoImplicit false
namespace WilliamsSSE.Paper.Spectrum
open Matrix Polynomial
open Module Module.End
variable {I J : Type}

def rat (A : Matrix I J ℕ) := A.map (Nat.castRingHom ℚ)

@[simp] theorem rat_apply (A : Matrix I J ℕ) (i j) : rat A i j = (A i j : ℚ) := rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def detP (A : Matrix I I ℕ) : ℚ[X] := (rat A).charpolyRev

theorem elementary (U : Matrix I J ℕ) (V : Matrix J I ℕ) : detP (U*V) = detP (V*U) := by
  unfold detP rat charpolyRev
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
    ← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul]

variable {A : Matrix I I ℕ} {q : ℕ}

def LinearDet (A : Matrix I I ℕ) (q : ℕ) : Prop := detP A = 1 - C (q:ℚ) * X

theorem nonempty (h : LinearDet A q) (hq : 0 < q) : Nonempty I := by
  by_contra hI
  have : IsEmpty I := not_nonempty_iff.mp hI
  have ht := congrArg (fun p : ℚ[X] => p.coeff 1) h
  simp [detP,Matrix.trace,coeff_one] at ht
  omega

theorem polynomial (h : LinearDet A q) (hq : 0 < q) :
    (rat A).charpoly = (X - C (q:ℚ)) * X ^ (Fintype.card I - 1) := by
  have : Nonempty I := nonempty h hq
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos
  have h' : (rat A).charpoly.reverse = 1 - C (q:ℚ) * X := by
    rw [Matrix.reverse_charpoly]
    exact h
  rw [Polynomial.reverse,Matrix.charpoly_natDegree_eq_dim] at h'
  have hh := congrArg (Polynomial.reflect (Fintype.card I)) h'
  rw [reflect_reflect,reflect_sub,reflect_one,← pow_one (X : ℚ[X]),
     reflect_C_mul_X_pow,revAt_le hi] at hh
  simp only [pow_one] at hh
  rw [hh,sub_mul,← pow_succ',Nat.sub_add_cancel hi]

theorem recurrence_rat (h : LinearDet A q) (hq : 0 < q) :
    rat A * (rat A) ^ Fintype.card I = (q:ℚ) • ((rat A) ^ Fintype.card I) := by
  have : Nonempty I := nonempty h hq
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos
  have hc := Matrix.aeval_self_charpoly (rat A)
  rw [polynomial h hq,map_mul,map_sub,map_pow,aeval_X,aeval_C] at hc
  have hh := congrArg (fun M => M * rat A) hc
  rw [Matrix.mul_assoc,Matrix.zero_mul,← pow_succ,Nat.sub_add_cancel hi,Matrix.sub_mul,
    sub_eq_zero,← Algebra.smul_def] at hh
  exact hh

theorem recurrence (h : LinearDet A q) (hq : 0 < q) :
    A * A ^ Fintype.card I = q • (A ^ Fintype.card I) := by
  have hh := recurrence_rat h hq
  unfold rat at hh
  rw [← Matrix.map_pow,← Matrix.map_mul] at hh
  ext i j
  have he := congrArg (fun M : Matrix I I ℚ => M i j) hh
  simp only [Matrix.map_apply,Nat.coe_castRingHom,Matrix.smul_apply,smul_eq_mul] at he
  simpa only [Matrix.smul_apply,smul_eq_mul] using (show
    (A * A ^ Fintype.card I) i j = q * (A ^ Fintype.card I) i j by exact_mod_cast he)

theorem multiplicity (h : LinearDet A q) (hq : 0 < q) :
    finrank ℚ (eigenspace (rat A).toLin' (q:ℚ)) ≤ 1 := by
  have hh := LinearMap.finrank_eigenspace_le (rat A).toLin' (q:ℚ)
  have hh' : ¬ IsRoot (X^(Fintype.card I-1) : ℚ[X]) (q:ℚ) := by
    simp [IsRoot,ne_of_gt hq]
  rw [charpoly_toLin',polynomial h hq,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ X_ne_zero)),
      rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero hh',add_zero] at hh
  exact hh

theorem multiple {K : Type} [AddCommGroup K] [Module ℚ K]
    (E : Submodule ℚ K) [FiniteDimensional ℚ E]
    (h : finrank ℚ E ≤ 1) {x y : K} (hx : x ∈ E) (hy : y ∈ E) (h0 : x ≠ 0) :
    ∃ c : ℚ, c • x = y := by
  let u : E := ⟨x,hx⟩
  have hn : u ≠ 0 := fun hu => h0 (congrArg Subtype.val hu)
  let : Nontrivial E := ⟨u,0,hn⟩
  have he : finrank ℚ E = 1 := Nat.le_antisymm h (Module.finrank_pos)
  have hs := (finrank_eq_one_iff_of_nonzero u hn).mp he
  have hv : (⟨y,hy⟩ : E) ∈ Submodule.span ℚ ({u} : Set E) := hs.symm ▸ Submodule.mem_top
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨c,congrArg Subtype.val hc⟩

theorem minors (h : LinearDet A q) (hq : 0 < q) (i j k l : I) :
    let B := A ^ Fintype.card I
    B i j * B k l = B i l * B k j := by
  let B := A ^ Fintype.card I
  have hb : rat B = (rat A) ^ Fintype.card I := Matrix.map_pow _ _ _
  have hh : rat A * rat B = (q:ℚ) • rat B := by rw [hb]; exact recurrence_rat h hq
  let E := eigenspace (rat A).toLin' (q:ℚ)
  have hc (s : I) : (rat B).col s ∈ E := by
    unfold E
    rw [mem_eigenspace_iff,toLin'_apply,
      ← mulVec_single_one, mulVec_mulVec,hh,smul_mulVec]
  have ht : rat B i j * rat B k l = rat B i l * rat B k j := by
    by_cases hj : (rat B).col j = 0
    · have hi : rat B i j = 0 := congrFun hj i
      have hk : rat B k j = 0 := congrFun hj k
      rw [hi,hk,zero_mul,mul_zero]
    obtain ⟨c,he⟩ := multiple E (multiplicity h hq) (hc j) (hc l) hj
    have hi : c * rat B i j = rat B i l := congrFun he i
    have hk : c * rat B k j = rat B k l := congrFun he k
    rw [← hi,← hk]
    ring
  simp only [rat_apply] at ht
  exact_mod_cast ht

end WilliamsSSE.Paper.Spectrum
