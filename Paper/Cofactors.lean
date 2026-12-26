import Paper.Minors

/-!
# Independent computation of the triangular columns

Each column uses only one pair of consecutive row prefixes. Repeated
selections of a column are allowed; their square minors are zero.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Minors
open Matrix Finset

variable {r k : ℕ} {J E : Type} [Fintype J] {g : ℤ}

def rows (Z : Matrix (Fin r) J ℤ) (h : k ≤ r) := Z.submatrix (Fin.castLE h) id

def minor (Z : Matrix (Fin r) J ℤ) (h : k ≤ r) (f : Fin k → J) :=
  Z.submatrix (Fin.castLE h) f

def coefs (U : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (g : ℤ) :=
  fun i => U.adjugate i (Fin.last k) / g

def candidate (Z : Matrix (Fin r) J ℤ) (h : k+1 ≤ r) (g : ℤ) (f : Fin (k+1) → J) :=
  Z.submatrix id f *ᵥ coefs (minor Z h f) g

variable {Z : Matrix (Fin r) J ℤ}

omit [Fintype J] in
theorem exact_division (h : k+1 ≤ r) (a : divides (rows Z (by omega : k ≤ r)) g)
    (f : Fin (k+1) → J) (i : Fin (k+1)) :
    g ∣ (minor Z h f).adjugate i (Fin.last k) := by
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last]
  exact dvd_mul_of_dvd_right (a (f ∘ i.succAbove)) _

omit [Fintype J] in
theorem effect (h : k+1 ≤ r) (a : divides (rows Z (by omega : k ≤ r)) g)
    (f : Fin (k+1) → J) (i : Fin (k+1)) :
    g * candidate Z h g f (Fin.castLE h i) =
      if i = Fin.last k then (minor Z h f).det else 0 := by
  let M := minor Z h f
  have u : g • coefs M g = M.adjugate.col (Fin.last k) :=
    funext fun i => Int.mul_ediv_cancel' (exact_division h a f i)
  change (g • (M *ᵥ coefs M g)) i = _
  rw [← mulVec_smul,u,← mulVec_single_one,mulVec_mulVec,mul_adjugate,
    smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  simp [M]

theorem generated_candidate (h : k+1 ≤ r) (f : Fin (k+1) → J) :
    generated Z (candidate Z h g f) := by
  classical
  have u : ∀ i, generated Z ((Z.submatrix id f).col i) :=
    fun i => ⟨_,mulVec_single_one Z (f i)⟩
  obtain ⟨U,w⟩ := (columns ..).mp u
  unfold candidate
  rw [← w]
  exact grows U ⟨_,rfl⟩

variable [Fintype E]

def combine (Z : Matrix (Fin r) J ℤ) (h : k+1 ≤ r) (g : ℤ)
    (f : E → Fin (k+1) → J) (c : E → ℤ) : Fin r → ℤ :=
  ∑ e, c e • candidate Z h g (f e)

theorem generated_combine (h : k+1 ≤ r) (f : E → Fin (k+1) → J) (c : E → ℤ) :
    generated Z (combine Z h g f c) := by
  choose y v using fun e => generated_candidate (Z:=Z) (g:=g) h (f e)
  refine ⟨∑ e, c e • y e,?_⟩
  rw [mulVec_sum,combine]
  exact sum_congr rfl (fun e _ => by rw [mulVec_smul,v])

omit [Fintype J] in
theorem effect_combine (h : k+1 ≤ r) (a : divides (rows Z (by omega : k ≤ r)) g)
    (f : E → Fin (k+1) → J) (c : E → ℤ) (i : Fin (k+1)) :
    g * combine Z h g f c (Fin.castLE h i) =
      if i = Fin.last k then ∑ e, c e * (minor Z h (f e)).det else 0 := by
  rw [combine,Finset.sum_apply,mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm g,effect h a]
  split <;> simp_all

end WilliamsSSE.Paper.Minors
end
