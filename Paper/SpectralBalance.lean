import Paper.ThetaScale

/-! # A normalizer whose image under substitution is again a normalizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M T : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  {k c p n m N l : ℕ} {P Q L D : Matrix I I Z} {e : I ↪ ℕ}
  {a b : I → M} {u v : I → T}

section
variable {R S : Type} [CommRing R] [CommRing S] {A B : Matrix I I R}

theorem inner {z : St R} {l : I ⊕ I ↪ ℕ} (p : ∀ i, l (.inl i)=e i)
    (h : Displays l z (fromBlocks A 0 0 B)) :
    Preserves e z A := by
  have a (f : Vec R) : project z f ∘ e = A *ᵥ (f ∘ e) := by
    funext j
    simpa [Matrix.fromBlocks_mulVec,Function.comp_def,p] using congrFun (h.named f) (.inl j)
  refine ⟨a,fun x => ?_⟩
  apply fill_eq
  · rw [a,show fill e x ∘ e = x from funext (fill_named x e)]
  intro k hk
  by_cases r : ∃ j, l (.inr j) = k
  · obtain ⟨j,rfl⟩ := r
    have t : (fill e x ∘ l) ∘ Sum.inr = 0 := by
      funext y
      apply fill_other
      intro i
      rw [← p]
      exact l.injective.ne (by simp)
    simpa [fromBlocks_mulVec,t] using congrFun (h.named (fill e x)) (.inr j)
  · have d : ∀ i, l i ≠ k := by
      rintro (i|i)
      · rw [p]; exact hk i
      exact fun a => r ⟨i,a⟩
    rw [h.other k d,fill_other x hk]

theorem balanced (e : I ↪ ℕ) (φ : R →+* S) (s : A*B=1) (t : B*A=1) :
    ∃ z, Preserves e z A ∧ Preserves e (push φ z) (φ.mapMatrix A) := by
  obtain ⟨j,h⟩ := Elementary.unused e I
  obtain ⟨z,u⟩ := Elementary.double s t j
  have q := Elementary.double (A:=φ.mapMatrix A) (D:=φ.mapMatrix B)
    (by rw [← map_mul,s,map_one]) (by rw [← map_mul,t,map_one])
  change Elementary.StableWord (Joint.diagBlock (φ.mapMatrix A) (φ.mapMatrix B)) at q
  change Displays j z (Joint.diagBlock A B) at u
  rw [← Joint.map φ A B] at q
  have p := display_map φ u q
  rw [Joint.map] at p
  exact ⟨z,inner h u,inner h p⟩
theorem balanced_det (e : I ↪ ℕ) (φ : R →+* S) {b : R} (d : b*A.det=1) :
    ∃ z, Preserves e z A ∧ Preserves e (push φ z) (φ.mapMatrix A) := by
  apply balanced e φ (B:=b • A.adjugate)
  · rw [Matrix.mul_smul,mul_adjugate,smul_smul,d,one_smul]
  rw [Matrix.smul_mul,adjugate_mul,smul_smul,d,one_smul]

end

theorem compatible (e : I ↪ ℕ) (c k : ℕ) (h : P.det.coeff 0=1) :
    ∃ z, Preserves e z ((reduce k).mapMatrix P) ∧
      Preserves e (push (scale c k) z) ((reduce k).mapMatrix ((substY c).mapMatrix P)) := by
  obtain ⟨b,t⟩ := polynomial_inverse k h
  let A := (reduce k).mapMatrix P
  have d : reduce k b * A.det = 1 := by rw [mul_comm,← RingHom.map_det,← map_mul,t]
  have t' : (scale c k).mapMatrix A = (reduce k).mapMatrix ((substY c).mapMatrix P) :=
    Matrix.ext fun i j => scale_reduce c k (P i j)
  rw [← t']
  exact balanced_det e _ d

end WilliamsSSE.Paper.Spectral
end
