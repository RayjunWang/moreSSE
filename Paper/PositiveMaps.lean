import Paper.Limit

/-!
# Finite matrix descriptions of positive stationary maps

Images of the individual standard generators need not initially occur
at a common level, nor commute literally with time on that level. Both
problems disappear after finite raises.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary

open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)

variable {m n a b : ℕ} {A : Mat m m} {B : Mat n n} {U V : Mat m n}

def Models (F : D B →ₗ[ℤ] D A) (U : Mat m n) (a : ℕ) : Prop :=
  ∀ i x, F (atLevel B i x) = atLevel A (i+a) (ints U *ᵥ x)

variable {F : D B →ₗ[ℤ] D A}

theorem Models.raise (h : Models F U a) (b : ℕ) : Models F (A^b*U) (a+b) := by
  intro i x
  rw [h i x,← Nat.add_assoc,ints_mul,← mulVec_mulVec,raise_by]

theorem Models.shift (h : Models F U a) (i : ℕ) :
    ∀ x, atLevel A (i+a+1) (ints (A*U) *ᵥ x) =
      atLevel A (i+a+1) (ints (U*B) *ᵥ x) := by
  intro x
  have ha := raise_by (A:=A) (i+a) 1 (ints U *ᵥ x)
  have hb := raise_by (A:=B) i 1 x
  rw [pow_one] at ha hb
  rw [ints_mul,ints_mul,← mulVec_mulVec,← mulVec_mulVec,ha,← h i x,
    Nat.add_right_comm i a 1,← h (i+1),hb]

theorem Models.rectify (h : Models F U a) :
    ∃ (V : Mat m n) (d : ℕ), A*V = V*B ∧ Models F V d := by
  obtain ⟨l,hl⟩ := eventual_matrix _ (h.shift 0)
  refine ⟨_,_,?_,h.raise l⟩
  rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,
    Matrix.mul_assoc,hl]

theorem Models.unique {G : D B →ₗ[ℤ] D A} (h : Models F U a) (g : Models G U a) :
    F = G := by
  apply LinearMap.ext
  intro y
  obtain ⟨i,x,rfl⟩ := represent y
  exact (h i x).trans (g i x).symm

theorem Models.same {u v : Rep A B} (h : Models F u.U u.a) (g : Models F v.U v.a) :
    u.Same v := by
  have hu := h.raise v.a
  have hv := g.raise u.a
  rw [Nat.add_comm v.a] at hv
  obtain ⟨l,hl⟩ := eventual_matrix (A:=A) (U:=A^v.a * u.U) (V:=A^u.a * v.U)
    (0 + (u.a + v.a)) (fun x => (hu 0 x).symm.trans (hv 0 x))
  exact ⟨l+v.a,l+u.a,by omega,by rwa [pow_add,pow_add,Matrix.mul_assoc,Matrix.mul_assoc]⟩

theorem Models.id (A : Mat m m) (a : ℕ) : Models (LinearMap.id : D A →ₗ[ℤ] D A) (A^a) a :=
  fun i x => (raise_by i a x).symm

theorem Models.comp {r : ℕ} {C : Mat r r} {W : Mat n r} {G : D C →ₗ[ℤ] D B}
    (h : Models F U a) (g : Models G W b) : Models (F.comp G) (U*W) (a+b) := by
  intro i x
  rw [LinearMap.comp_apply,g,h,Nat.add_assoc,Nat.add_comm b a,
    mulVec_mulVec,ints_mul]

theorem Models.id_pow {U : Mat m m} (h : Models (LinearMap.id : D A →ₗ[ℤ] D A) U a) :
    ∃ r : ℕ, A^r * U = A^r * A^a :=
  eventual_matrix (A:=A) (0+a) fun x => (h 0 x).symm.trans (Models.id A a 0 x)

theorem first_level (F : D B →ₗ[ℤ] D A) (hF : ∀ z, cone B z → cone A (F z)) :
    ∃ (a : ℕ) (U : Mat m n), ∀ x, F (atLevel B 0 x) = atLevel A a (ints U *ᵥ x) := by
  have each (j : Fin n) : cone B (atLevel B 0 (Pi.single j 1)) := by
    refine ⟨0,_,?_,rfl⟩
    intro i
    simp only [Pi.single_apply]
    split <;> simp
  choose k y hy he using fun j => hF _ (each j)
  let a := Finset.univ.sup k
  let z (j : Fin n) := ints (A^(a-k j)) *ᵥ y j
  have hz (j : Fin n) : ∀ i, 0 ≤ z j i := nonnegative _ (hy j)
  let U : Mat m n := Matrix.of fun i j => (z j i).toNat
  have hc (j : Fin n) : (ints U).col j = z j := by
    funext i
    exact Int.toNat_of_nonneg (hz j i)
  refine ⟨a,U,?_⟩
  have e : F.comp (atLevel B 0) = (atLevel A a).comp (toLin' (ints U)) := by
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro j
    have hj : k j ≤ a := Finset.le_sup (f:=k) (Finset.mem_univ j)
    simp only [LinearMap.comp_apply,toLin'_apply,Pi.basisFun_apply,mulVec_single_one,hc]
    exact ((raise_to (A:=A) (k j) a hj _).trans (he j)).symm
  exact fun x => LinearMap.congr_fun e x

theorem positive_matrix (F : D B →ₗ[ℤ] D A)
    (hF : ∀ z, cone B z → cone A (F z)) (ht : ∀ z, F (time B z) = time A (F z)) :
    ∃ (V : Mat m n) (d : ℕ), A*V = V*B ∧ Models F V d := by
  obtain ⟨a,U,h⟩ := first_level F hF
  have hu : Models F U a := by
    intro i x
    induction i with
    | zero => rw [Nat.zero_add,h]
    | succ i ih =>
      rw [← time_at,ht,ih,time_at,Nat.succ_add]
  exact hu.rectify

end WilliamsSSE.Paper.Stationary
end
