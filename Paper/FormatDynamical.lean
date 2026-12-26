import Paper.FormatTotal
import Paper.BilateralWilliams

/-! # The total binary language for topological conjugacy -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes.Language
open Polynomial
open Binary.Format (Positive)
open ShortLag (digits)

open WilliamsSSE.Paper.Conjugacy (EdgeConjugate classification)

def Dynamical (w : List Bool) : Prop :=
  ∃ A B : WilliamsSSE.Square, stream (Binary.code (A,B)) = w ∧ EdgeConjugate A B

theorem dynamical_iff (w : List Bool) : Dynamical w ↔ Yes w := by
  simp only [Dynamical,Yes,classification]

theorem both_languages :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Program Q k) (P : Polynomial ℕ),
      ∀ w : List Bool, Bounded D P Yes w ∧ Bounded D P Dynamical w := by
  have h : Dynamical = Yes := funext fun _ => propext (dynamical_iff _)
  obtain ⟨Q,u,k,D,P,e⟩ := all_strings
  rw [h]
  exact ⟨Q,u,k,D,P,fun w => ⟨e w,e w⟩⟩

theorem encoded :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Program Q k) (P : Polynomial ℕ),
    ∀ A B : WilliamsSSE.Square,
      let w := stream (Binary.code (A,B))
      let N := w.length
      let L := P.eval N
      ∃ t : ℕ, ∃ o, Path D (L+1) t (D.start w) o ∧
        D.step o = none ∧ (WilliamsSSE.SSE A B ↔ D.answer o.state = true) ∧
        t < 2^L ∧ t < 2^((N+2)^digits (N+2)) := by
  obtain ⟨Q,u,k,D,P,e⟩ := all_strings
  refine ⟨Q,u,k,D,P,fun A B => ?_⟩
  obtain ⟨t,o,p,z,s,c,d⟩ := e (stream (Binary.code (A,B)))
  have m : Yes (stream (Binary.code (A,B))) ↔ WilliamsSSE.SSE A B := by
    rw [yes_stream,Binary.Format.positive_iff,Binary.Format.pair_code]
    exact and_iff_right (Binary.Format.valid_code _)
  exact ⟨t,o,p,z,m.symm.trans s,c,d⟩

end WilliamsSSE.Paper.Machine.Bit.Tapes.Language
end
