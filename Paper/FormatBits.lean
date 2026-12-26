import Paper.FormatSpace
import Paper.HeadDecision
import Mathlib.Data.List.Induction

/-! # Canonical binary strings are precisely the ones beginning in a one -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes.Language
open Polynomial
open Binary.Format (Positive)
open ShortLag (digits)
variable {Q : Type} {k n t s x : ℕ} {D : Program Q k} {p q : Frame Q k} {w : List Bool}

def Yes (w : List Bool) : Prop :=
  ∃ A B : WilliamsSSE.Square, stream (Binary.code (A,B)) = w ∧ WilliamsSSE.SSE A B

theorem yes_stream (x : ℕ) : Yes (stream x) ↔ Positive x := by
  unfold Yes Positive
  simp only [stream_injective.eq_iff]

theorem start_bit (hx : x ≠ 0) : (stream x).head? = some true := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases d : x/2 = 0
    · have v : x=1 := by omega
      subst x
      rw [stream,if_neg (by decide),d,stream,if_pos rfl]
      rfl
    obtain ⟨a,u,hu⟩ := List.exists_cons_of_ne_nil (show stream (x/2) ≠ [] from by
      intro t
      have h := ih (x/2) (by omega) d
      simp [t] at h)
    have h := ih (x/2) (by omega) d
    rw [stream,if_neg hx,hu]
    rwa [hu] at h

theorem Yes.leading (p : Yes w) : w.head? = some true := by
  obtain ⟨A,B,rfl,_⟩ := p
  exact start_bit (Nat.ne_of_gt ((by positivity : 0 < 2^Binary.size (A,B)).trans_le
    (Binary.bounds (A,B)).1))

theorem from_bits (h : w.head? = some true) : ∃ x : ℕ, x ≠ 0 ∧ stream x = w := by
  cases w with
  | nil => contradiction
  | cons b v =>
    obtain rfl : b = true := Option.some.inj h
    clear h
    induction v using List.reverseRecOn with
    | nil =>
      refine ⟨1,by decide,?_⟩
      rw [stream,if_neg (by decide),show 1/2=(0:ℕ) by decide,stream,if_pos rfl]
      rfl
    | append_singleton v b ih =>
      obtain ⟨x,hx,e⟩ := ih
      have ht : top b x ≠ 0 := by unfold top; omega
      refine ⟨top b x,ht,?_⟩
      have z : Explicit.oddBit (top b x) = b := low_top _ _
      rw [stream,if_neg ht,drop_top,z,e]
      rfl

end WilliamsSSE.Paper.Machine.Bit.Tapes.Language
end
