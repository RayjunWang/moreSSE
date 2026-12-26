import Paper.ImageEncoded

/-! # The exact word has polynomial total binary length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

open Fast Fast.Route
open WilliamsSSE.Signed (Chain)
open ShortLag (digits)
open Machine.Binary
open Finset
variable {F : Z m m} {G : Z n n} {X : Z m n} {w : List Letter}

theorem list_size :
    ∃ Q : Polynomial ℕ, ∀ {m n l : ℕ} {F : Z m m} {G : Z n n} {X : Z m n} {V : Z n m},
    F*X=X*G → X*V=F^l → V*X=G^l → 0 < l →
    ∃ w, Written F G X w ∧ Runs F G w ∧ w.length=2*l ∧
      digits (string w) ≤ Q.eval (measure F G X l) := by
  obtain ⟨P,h⟩ := bounded_literal
  obtain ⟨Q,u⟩ := charges_poly P
  refine ⟨Q,?_⟩
  intro m n l F G X V e f g p
  obtain ⟨w,v,r,s⟩ := (h e f g p).written
  refine ⟨w,v,v.runs,r,(string_size s).trans (le_trans ?_ (u (measure F G X l)))⟩
  have a : l ≤ measure F G X l := by unfold measure; omega
  have b : max m n ≤ measure F G X l := by unfold measure; omega
  rw [r]
  unfold charges oneSize
  gcongr

end WilliamsSSE.Paper.ImageBasis
end
