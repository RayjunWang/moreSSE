import SSE
import Paper.LagBinary
import Paper.IdentificationResult
import Paper.FormatDynamical

/-!
# Strong shift equivalence is decidable and an SSE-based zero-knowledge identification

The four conjuncts have the scopes of Theorems 1.1, 21.1, 21.2 and 22.1.
Only the last one has a security hypothesis. The witness-returning function,
the space-bounded decider and the lag estimate serve distinct purposes.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper

open Machine.Bit.Tapes (stream Program Path)

theorem main_results :
    (∃ solve : Code × Code → Option Word, Computable solve ∧
      ∀ p, ((solve p).isSome = true ↔ SSE (decode p.1) (decode p.2)) ∧
        ∀ w, solve p = some w → ValidWord (decode p.1) (decode p.2) w) ∧
    (∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Program Q k) (P : Polynomial ℕ),
      ∀ A B : Square,
        let input := stream (Machine.Binary.code (A,B))
        let N := input.length
        let L := P.eval N
        ∃ t : ℕ, ∃ o, Path D (L+1) t (D.start input) o ∧
          D.step o = none ∧ (SSE A B ↔ D.answer o.state = true) ∧
          t < 2^L ∧ t < 2^((N+2)^ShortLag.digits (N+2))) ∧
    (∀ A B : Square,
      let N := (stream (Machine.Binary.code (A,B))).length
      ShortLag.Both A B (2^64 * N^34)) ∧
    (SSEID.Circuit.Encoding.BitHypothesis → ∃ G, SSEID.Circuit.Encoding.Result G) :=
  ⟨strongShiftEquivalence_decidable, Machine.Bit.Tapes.Language.encoded,
    ShortLag.binary_lag, SSEID.Circuit.Encoding.result⟩

end WilliamsSSE.Paper
