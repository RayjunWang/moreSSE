import Paper.Limit

/-!
# Signed stationary matrices and common levels

The direct limit is torsion free and its rational rank is bounded by
the number of generators at a level. Every time-commuting linear map
has a single exact matrix after sufficiently many raises.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary

open Williams Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
abbrev ZMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
variable {m n r a b : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {U V : ZMat m n}

theorem common {J : Type} [Fintype J] (x : J → D A) :
    ∃ (k : ℕ) (v : J → Column m), ∀ i, atLevel A k (v i) = x i := by
  choose l y h using fun j => represent (x j)
  let k := Finset.univ.sup l
  refine ⟨k,fun i => ints (A^(k-l i)) *ᵥ y i,fun i => ?_⟩
  exact (raise_to _ _ (Finset.le_sup (f:=l) (Finset.mem_univ i)) _).trans (h i)

theorem torsion_free (A : Mat m m) : Module.IsTorsionFree ℤ (D A) := by
  constructor
  intro r hr x y h
  obtain ⟨i,u,v,hu,hv⟩ := Module.DirectLimit.exists_of₂ x y
  change atLevel A i u = x at hu
  change atLevel A i v = y at hv
  subst x y
  change r • atLevel A i u = r • atLevel A i v at h
  rw [← map_smul,← map_smul] at h
  obtain ⟨d,hd⟩ := eventual h
  rw [mulVec_smul,mulVec_smul] at hd
  have e : ints (A^d) *ᵥ u = ints (A^d) *ᵥ v :=
    (Module.IsTorsionFree.isSMulRegular (M:=Column m) hr) hd
  exact (raise_by i d u).symm.trans ((congrArg (atLevel A (i+d)) e).trans (raise_by i d v))

theorem rank_bound {J : Type} [Fintype J] {x : J → D A}
    (h : LinearIndependent ℤ x) : Fintype.card J ≤ m := by
  obtain ⟨k,v,hv⟩ := common x
  have he : atLevel A k ∘ v = x := funext hv
  rw [← he] at h
  have hh := (LinearIndependent.of_comp (atLevel A k) (v:=v) h).fintype_card_le_finrank
  simpa only [Column,Module.finrank_pi,Fintype.card_fin] using hh

theorem signed_eventual (i : ℕ)
    (h : ∀ x, atLevel A i (U *ᵥ x) = atLevel A i (V *ᵥ x)) :
    ∃ l : ℕ, ints A ^ l * U = ints A ^ l * V := by
  choose l hl using fun j : Fin n => eventual (h (Pi.single j 1))
  let t := Finset.univ.sup l
  refine ⟨t,?_⟩
  ext a j
  have hj : l j ≤ t := Finset.le_sup (f:=l) (Finset.mem_univ j)
  have hh := congrArg (fun z => ints (A^(t-l j)) *ᵥ z) (hl j)
  simp only [mulVec_mulVec,ints_pow,← Matrix.mul_assoc,← pow_add,Nat.sub_add_cancel hj] at hh
  rw [mulVec_single_one,mulVec_single_one] at hh
  exact congrFun hh a

def Describes (F : D B →ₗ[ℤ] D A) (U : ZMat m n) (a : ℕ) : Prop :=
  ∀ i x, F (atLevel B i x) = atLevel A (i+a) (U *ᵥ x)

variable {F G : D B →ₗ[ℤ] D A}

theorem Describes.raise (h : Describes F U a) (b : ℕ) :
    Describes F (ints A^b * U) (a+b) := by
  intro i x
  rw [h i x,← Nat.add_assoc,← ints_pow,← mulVec_mulVec,raise_by]

theorem Describes.rectify (h : Describes F U a) :
    ∃ (V : ZMat m n) (d : ℕ), ints A*V = V*ints B ∧ Describes F V d := by
  have e (x : Column n) : atLevel A (0+a+1) ((ints A*U) *ᵥ x) =
      atLevel A (0+a+1) ((U*ints B) *ᵥ x) := by
    have ha := raise_by (A:=A) (0+a) 1 (U *ᵥ x)
    have hb := raise_by (A:=B) 0 1 x
    rw [pow_one] at ha hb
    rw [← mulVec_mulVec,← mulVec_mulVec,ha,← h 0 x,
      Nat.add_right_comm 0 a 1,← h (0+1),hb]
  obtain ⟨l,hl⟩ := signed_eventual _ e
  refine ⟨_,_,?_,h.raise l⟩
  rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,Matrix.mul_assoc,hl]

theorem Describes.unique (h : Describes F U a) (g : Describes G U a) : F = G := by
  apply LinearMap.ext
  intro y
  obtain ⟨i,x,rfl⟩ := represent y
  exact (h i x).trans (g i x).symm

theorem Describes.eq_iff (h : Describes F U a) (g : Describes G V b) :
    F = G ↔ ∃ i j, a+i=b+j ∧ ints A^i * U = ints A^j * V := by
  constructor
  · intro he
    subst G
    have hg := g.raise a
    rw [Nat.add_comm b a] at hg
    obtain ⟨l,hl⟩ := signed_eventual (A:=A) (U:=ints A^b * U) (V:=ints A^a * V)
      (0 + (a + b)) (fun x => (h.raise b 0 x).symm.trans (hg 0 x))
    exact ⟨l+b,l+a,by omega,by rwa [pow_add,pow_add,Matrix.mul_assoc,Matrix.mul_assoc]⟩
  · rintro ⟨i,j,he,hu⟩
    have hh := h.raise i
    rw [he,hu] at hh
    exact hh.unique (g.raise j)

theorem signed_matrix (F : D B →ₗ[ℤ] D A) (ht : ∀ z, F (time B z) = time A (F z)) :
    ∃ (U : ZMat m n) (a : ℕ), ints A*U=U*ints B ∧ Describes F U a := by
  obtain ⟨k,v,hv⟩ := common (fun j : Fin n => F (atLevel B 0 (Pi.single j 1)))
  let W := Matrix.of fun i j => v j i
  have e : F.comp (atLevel B 0) = (atLevel A k).comp (toLin' W) := by
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro j
    simp only [LinearMap.comp_apply,toLin'_apply,Pi.basisFun_apply,mulVec_single_one]
    exact (hv j).symm
  have hh : Describes F W k := by
    intro i x
    induction i with
    | zero =>
      rw [Nat.zero_add]
      exact LinearMap.congr_fun e x
    | succ i ih => rw [← time_at,ht,ih,time_at,Nat.succ_add]
  exact hh.rectify

end WilliamsSSE.Paper.Stationary
end
