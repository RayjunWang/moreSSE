import Paper.BilateralWilliams
import Paper.HeadDecision

/-!
# Time and space of the decision for conjugacy of edge shifts
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical

open Machine.Bit.Tapes (stream Program Path)

theorem conjugacy_machine :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Program Q k) (P : Polynomial ℕ),
    ∀ A B : Square,
      let input := stream (Machine.Binary.code (A,B))
      let N := input.length
      let L := P.eval N
      ∃ t : ℕ, ∃ o, Path D (L+1) t (D.start input) o ∧
        D.step o = none ∧ (EdgeConjugate A B ↔ D.answer o.state = true) ∧
        t < 2^(L+N+2) ∧ t < 2*(N+2^((N+2)^ShortLag.digits (N+2))+1) := by
  simp_rw [classification]
  exact Machine.Bit.Tapes.sse

end WilliamsSSE.Paper.Conjugacy
end
