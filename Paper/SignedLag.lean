import Paper.Dual
import Paper.Spectrum

/-!
# Signed stationary isomorphisms

Having no positivity assumption on the isomorphism, we use signed
rectangles. The direct-limit proof constructs an integral lag pair.
The triangle theorem yields signed words with literal delayed matrix.
-/

set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat Chain)
open Matrix

variable {m n r a b : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {X : ZMat m n} {Y : ZMat n r} {F : D B →ₗ[ℤ] D A} {G : D C →ₗ[ℤ] D B}

theorem Describes.comp (h : Describes F X a) (g : Describes G Y b) :
    Describes (F.comp G) (X*Y) (a+b) := by
  intro i x
  rw [LinearMap.comp_apply,g,h,Nat.add_assoc,Nat.add_comm b a,mulVec_mulVec]

theorem Describes.id (A : Mat m m) (a : ℕ) :
    Describes (LinearMap.id : D A →ₗ[ℤ] D A) (ints A^a) a := by
  rw [← ints_pow]
  exact fun i x => (raise_by i a x).symm

theorem Describes.id_pow {W : ZMat m m}
    (h : Describes (LinearMap.id : D A →ₗ[ℤ] D A) W a) :
    ∃ r : ℕ, ints A^r * W = ints A^r * ints A^a :=
  signed_eventual (A:=A) (0+a) fun x => (h 0 x).symm.trans (Describes.id A a 0 x)

theorem raise_product (h : ints A*X=X*ints B) (Y : ZMat n r) (i j : ℕ) :
    ints A^(i+j)*(X*Y) = ints A^i*X*(ints B^j*Y) := by
  rw [pow_add,Matrix.mul_assoc,← Matrix.mul_assoc (ints A^j),intertwine h,
    Matrix.mul_assoc,Matrix.mul_assoc]

def StationaryIso (e : D B ≃ₗ[ℤ] D A) : Prop := ∀ z, e (time B z) = time A (e z)
variable {e : D B ≃ₗ[ℤ] D A}

theorem StationaryIso.inv (h : StationaryIso e) : StationaryIso e.symm := by
  intro z
  apply e.injective
  rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]

theorem StationaryIso.pair (h : StationaryIso e) :
    ∃ (X : ZMat m n) (Y : ZMat n m) (a b : ℕ),
      Describes e.toLinearMap X a ∧ Describes e.symm.toLinearMap Y b ∧
      PositiveDelay.Signed (ints A) (ints B) X Y (a+b) := by
  obtain ⟨U,c,hU,hF⟩ := signed_matrix e.toLinearMap h
  obtain ⟨V,d,hV,hG⟩ := signed_matrix e.symm.toLinearMap h.inv
  have ha : Describes (LinearMap.id : D A →ₗ[ℤ] D A) (U*V) (c+d) := by
    have hf := hF.comp hG
    have hi : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun z => e.apply_symm_apply z)
    rwa [hi] at hf
  have hb : Describes (LinearMap.id : D B →ₗ[ℤ] D B) (V*U) (d+c) := by
    have hg := hG.comp hF
    have hi : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun z => e.symm_apply_apply z)
    rwa [hi] at hg
  obtain ⟨i,hi⟩ := ha.id_pow
  obtain ⟨j,hj⟩ := hb.id_pow
  refine ⟨_,_,_,_,hF.raise i,hG.raise j,?_⟩
  constructor
  · rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,hU,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,hV,Matrix.mul_assoc]
  · rw [← raise_product hU,Nat.add_comm i j,pow_add (ints A) j i,Matrix.mul_assoc,hi,
      ← pow_add,← pow_add,show j+(i+(c+d))=c+i+(d+j) by omega]
  · rw [← raise_product hV,Nat.add_comm j i,pow_add (ints B) i j,Matrix.mul_assoc,hj,
      ← pow_add,← pow_add,show i+(j+(d+c))=c+i+(d+j) by omega]

theorem StationaryIso.word (h : StationaryIso e) {H : Type} [AddCommGroup H]
    (s : MatrixRule H) :
    ∃ (X : ZMat m n) (a : ℕ) (v : H),
      Describes e.toLinearMap X a ∧ Chain s (ints A) (ints B) X v := by
  obtain ⟨_,_,_,_,hu,_,hw⟩ := h.pair
  obtain ⟨k,v,w⟩ := WilliamsSSE.Signed.integral s hw.forward hw.first hw.second
  exact ⟨_,_,v,hu.raise k,w⟩

def detSigned (X : ZMat m m) : Polynomial ℚ :=
  (X.map (Int.castRingHom ℚ)).charpolyRev

theorem det_chain {H : Type} [AddCommGroup H] {s : MatrixRule H}
    {M : ZMat m m} {N : ZMat n n} {v : H} (w : Chain s M N X v) :
    detSigned M = detSigned N := by
  induction w with
  | nil => rfl
  | cons P Q _ ih =>
    refine Eq.trans ?_ ih
    unfold detSigned charpolyRev
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
      ← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul]

theorem det_cast (A : Mat m m) : detSigned (ints A) = Spectrum.detP A := by
  have hh : (ints A).map (Int.castRingHom ℚ) = Spectrum.rat A := by ext; simp
  unfold detSigned Spectrum.detP
  rw [hh]

theorem StationaryIso.determinant (h : StationaryIso e) :
    Spectrum.detP A = Spectrum.detP B := by
  obtain ⟨_,_,_,_,w⟩ := h.word (SG.rule 1)
  exact (det_cast A).symm.trans ((det_chain w).trans (det_cast B))

theorem StationaryIso.trace (h : StationaryIso e) (d : ℕ) [NeZero d] :
    Matrix.trace (A^d) = Matrix.trace (B^d) := by
  obtain ⟨_,_,_,_,w⟩ := h.word (SG.rule 1)
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    have he := Streams.trace_chain w d
    rw [← ints_pow,← ints_pow] at he
    have q {r : ℕ} (M : Mat r r) : Matrix.trace (ints M) = (↑(Matrix.trace M) : ℤ) := by
      simp [ints,Matrix.trace]
    rwa [q,q,Int.ofNat_inj] at he

open Streams Finset Periods
theorem StationaryIso.exact (h : StationaryIso e) (d : ℕ) (hd : 0 < d) :
    (exacts A d).card = (exacts B d).card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let : NeZero d := ⟨ne_of_gt hd⟩
    have ht := h.trace d
    have z := Nat.mem_divisors_self d (NeZero.ne d)
    let g {r : ℕ} (M : Mat r r) (i : ℕ) := (exacts M i).card
    have v : ∑ i ∈ d.divisors.erase d, g A i = ∑ i ∈ d.divisors.erase d, g B i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ne,u⟩ := mem_erase.mp hi
      exact ih i ((Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors u)).lt_of_ne ne)
        (Nat.pos_of_mem_divisors u)
    rw [trace_eq_sum,trace_eq_sum,← add_sum_erase _ (g A) z,← add_sum_erase _ (g B) z,v] at ht
    exact Nat.add_right_cancel ht

theorem StationaryIso.periods (h : StationaryIso e) (d : ℕ) [NeZero d] :
    count d A = count d B := by
  rw [← exact_count,← exact_count]
  exact h.exact d (NeZero.pos d)

end WilliamsSSE.Paper.Stationary
end
