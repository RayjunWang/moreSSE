import Paper.ImagePolynomial

/-! # A bit-size bound with the prescribed forward matrix fixed -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}


theorem bounded_literal :
    ∃ P : Polynomial ℕ, ∀ {m n l : ℕ} {F : Z m m} {G : Z n n} {X : Z m n} {V : Z n m},
    F*X=X*G → X*V=F^l → V*X=G^l → 0 < l →
    Path (max m n) (P.eval (measure F G X l)) F G X (2*l) := by
  obtain ⟨P,h⟩ := word_polynomial
  refine ⟨P,?_⟩
  intro m n l F G X V e f g p
  rw [two_mul]
  have z := literal (input_small F) (input_small G) (input_small X) e f g p
  exact z.weaken le_rfl (le_trans (word_dominates (by unfold measure; omega)
    (by unfold measure; omega) (by unfold measure; omega) (by unfold measure; omega)
    (by unfold measure; omega) (by unfold measure; omega)) (h (measure F G X l)))

end WilliamsSSE.Paper.ImageBasis
end
