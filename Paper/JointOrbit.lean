import Paper.JointAction

/-! # Forgetting a marking is passage to an orbit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {X X' Y' : Matrix I I ℕ}

namespace Classifier

variable (c : Classifier A E)

theorem orbits (x y : Mark A) :
    Subdivision.SSE x.B y.B ↔ ∃ f ∈ c.actionGroup, f (c.pay y) = c.pay x := by
  constructor
  · intro e
    obtain ⟨R,w⟩ := word_of_sse e
    obtain ⟨l,S,t,_⟩ := inverse_word w
    let s := compose (compose x.lag t) y.lag.flip
    refine ⟨_,c.permutation_mem s,?_⟩
    rw [permutation_apply,eq_comm,← c.test]
    change Realizes x.B y.B (x.V * (x.U * R * y.V * y.U))
    rw [Matrix.mul_assoc (x.U * R),y.lag.last,Matrix.mul_assoc x.U,
      ← Matrix.mul_assoc,x.lag.last]
    exact word ((Word.delay _ _).join (w.join (Word.delay _ _)))
  rintro ⟨f,⟨P,X,n,s,h⟩,e⟩
  rw [h] at e
  obtain ⟨_,w⟩ := (c.test _ _).mpr e.symm
  exact w.sse

end Classifier

end WilliamsSSE.Paper.Joint
end
