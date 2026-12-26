import Paper.FormatBits
import Paper.TapeTiming

/-! # The numerical bound on all natural-number inputs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes.Language
open Polynomial
open Binary.Format (Positive)
open ShortLag (digits)
variable {Q : Type} {k n t s x : ℕ} {D : Program Q k} {p q : Frame Q k} {w : List Bool}

theorem numerical :
    ∃ (R : Type) (_ : Fintype R) (k : ℕ) (M : Device R k) (P : Polynomial ℕ),
    ∀ x : ℕ,
      let N := digits x
      let L := P.eval N
      ∃ t : ℕ, ∃ o : Point R k, Track M (2^L-1) t (M.start x) o ∧
        M.step o = none ∧ (Positive x ↔ o.2 0 = 0) ∧ 2*(N+t+1) < 2^L ∧
        2*(N+t+1) < 2^((N+2)^digits (N+2)) := by
  obtain ⟨R,u,k,D,P,w⟩ := Binary.Format.total_machine
  refine ⟨Explicit.State R (Explicit.threshold P),inferInstance,k,
    Explicit.prepare D P,Explicit.polynomial P,fun x => ?_⟩
  obtain ⟨t,v,b,h,e,l⟩ := w x
  obtain ⟨j,o,p,z,r,m⟩ := Explicit.tape_timing b h l
  exact ⟨j,o,p,z,e.trans r,m.trans_le (Nat.pow_le_pow_right (by decide) (min_le_left ..)),
    m.trans_le (Nat.pow_le_pow_right (by decide) (min_le_right ..))⟩

end WilliamsSSE.Paper.Machine.Bit.Tapes.Language
end
