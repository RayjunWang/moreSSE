import Paper.BoundedLanguage

/-!
# Agreement with a single tape machine on every string
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)

open Tapes

theorem agreement :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Program Q k) (P : Polynomial ℕ),
      ∀ w : List Bool,
        let N := w.length
        let L := P.eval N
        ∃ t : ℕ, ∃ o, Path D (L+1) t (D.start w) o ∧
          D.step o = none ∧ D.answer o.state = accept w ∧
          (D.answer o.state = true ↔ Language.Dynamical w) ∧
          (D.answer o.state = true ↔ Language.Yes w) ∧
          (unpack w = none → D.answer o.state = false) ∧
          t < 2^L ∧ t < 2^((N+2)^digits (N+2)) := by
  obtain ⟨Q,u,k,D,P,h⟩ := Language.all_strings
  refine ⟨Q,u,k,D,P,fun w => ?_⟩
  obtain ⟨t,o,r,z,a,b,c⟩ := h w
  have e := Bool.eq_iff_iff.mpr (a.symm.trans (accept_iff w).symm)
  refine ⟨t,o,r,z,e,a.symm.trans (Language.dynamical_iff w).symm,a.symm,?_,b,c⟩
  intro j
  rw [e]
  have f : ¬Canonical w := by
    intro ok
    rw [unpack,if_pos ok] at j
    contradiction
  rw [accept,if_neg f]

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
