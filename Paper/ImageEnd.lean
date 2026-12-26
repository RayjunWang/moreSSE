import Paper.ImageLadder

/-! # The image of a surjection after dualizing -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}
variable {F : Z m m} {G : Z n n} {X : Z m n} {i j : ℕ}

variable {E : Z k n} {T : Z k k}

theorem quotient {V : Z n m} (h : Layer F X l C) (q : X*V=F^l) (p : C*E=X) :
    ∃ S, E*S = (1 : Z k k) := by
  obtain ⟨S,r⟩ := h.last q
  exact ⟨S,cancel h.independent (by rw [← Matrix.mul_assoc,p,r,Matrix.mul_one])⟩

theorem dual_layer {S : Z n k} {W : Z n k} (q : E*S=1) (w : W*E=G^l) :
    Layer Gᵀ Eᵀ l Eᵀ := by
  have z : Sᵀ*Eᵀ=1 := by rw [← transpose_mul,q,transpose_one]
  constructor
  · intro x y p
    have e := congrArg (fun v => Sᵀ *ᵥ v) p
    simpa only [mulVec_mulVec,z,one_mulVec] using e
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,0,by simp⟩
  rintro ⟨x,y,rfl⟩
  refine ⟨x+Wᵀ *ᵥ y,?_⟩
  rw [mulVec_add,mulVec_mulVec,← transpose_mul,w,transpose_pow]

theorem dual_time (h : Layer F X l C) (f : C*T=F*C) (e : F*X=X*G) (p : C*E=X) :
    Gᵀ*Eᵀ=Eᵀ*Tᵀ := by
  rw [← transpose_mul,← transpose_mul]
  have w : E*G = T*E := cancel h.independent (by
    rw [← Matrix.mul_assoc,p,← Matrix.mul_assoc,f,Matrix.mul_assoc,p,e])
  rw [w]

theorem dual_dimension {S : Z n k} (q : E*S=1) : k ≤ n := by
  have e : S.mulVec.Injective := by
    intro x y p
    have z := congrArg (fun v => E *ᵥ v) p
    simpa only [mulVec_mulVec,q,one_mulVec] using z
  have y := (mulVec_injective_iff.mp e).fintype_card_le_finrank
  simpa [finrank_pi] using y

end WilliamsSSE.Paper.ImageBasis
end
