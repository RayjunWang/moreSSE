import Paper.TransferSpares

/-! # Exact transfer, without a surjectivity or determinant hypothesis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transfer
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Matrix
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R} {W : St S}

/-- Transport any chosen lift of the left member of a self-pair to
a lift of the right member. Conjugation holds in the Steinberg group,
before passing to the relative subgroup or modding out constants. -/
theorem transfer (φ : R →+* S)
    (N X : Matrix n n R)
    (h : Preserves l W (φ.mapMatrix N))
    (hz : Displays l z (1+N*X)) :
    ∃ w : St R, Displays l w (1+X*N) ∧ W * push φ w = push φ z * W := by
  have unit := (change_ring φ hz).1
  obtain ⟨r,L,U,p⟩ := find_pairing W l
  let C := 1 + N*X
  let D := 1 + X*N
  let B := C.adjugate
  let E := D.adjugate
  have u : D.det = 1 := by unfold D; rw [det_one_add_mul_comm,unit]
  have b : B*C = 1 := by unfold B; rw [adjugate_mul,show C.det = 1 from unit,one_smul]
  have b' : C*B = 1 := by unfold B; rw [mul_adjugate,show C.det = 1 from unit,one_smul]
  have e : E*D = 1 := by unfold E; rw [adjugate_mul,u,one_smul]
  have e' : D*E = 1 := by unfold E; rw [mul_adjugate,u,one_smul]
  obtain ⟨rel,s,t⟩ := inverse_laws N X B E b e'
  let Q := four l r L N X B
  let K := four l r L 1 (X*N) E
  have q : Displays (join p.apart) Q (fromBlocks C 0 0 E) := by
    have a := p.four_display N X B b b'
    rw [s] at a
    exact a
  have k : Displays (join p.apart) K (fromBlocks D 0 0 E) := by
    have a := p.four_display 1 (X*N) E (by rw [one_mul]; exact e) (by rw [one_mul]; exact e')
    rw [one_mul,t] at a
    exact a
  let y := z⁻¹ * Q
  have hy : Displays (join p.apart) y (fromBlocks 1 0 0 E) := by
    have a := (first_display p.apart (inv_display hz b)).mul q
    simp only [fromBlocks_multiply,b,mul_zero,zero_mul,add_zero,zero_add,one_mul] at a
    exact a
  have comm := p.commutes (change_ring φ (second_only p.apart hy)).2
  refine ⟨K * y⁻¹,first_only p.apart ?_,?_⟩
  · apply cancel_display hy
    rw [inv_mul_cancel_right,fromBlocks_multiply]
    simpa using k
  · have a : W * push φ K = push φ Q * W := p.transfer φ N X B E h rel
    rw [map_mul,map_inv,← mul_assoc,a,mul_assoc,← comm.inv_left.eq,← mul_assoc,
      ← map_inv,← map_mul,show Q * y⁻¹ = z by unfold y; group]

end WilliamsSSE.Paper.Transfer
end
