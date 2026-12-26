import Paper.FormatTest
import Paper.StackDecision

/-! # A decision procedure on every natural number, rejecting malformed input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Binary.Format
open Polynomial
open ShortLag (digits)
open scoped Classical

def raw : View ℕ := ⟨digits,id,⟨Polynomial.X,fun x => by
  rw [eval_X]
  exact (fits x).le⟩,fun _ => []⟩

theorem language : PSPACE raw Positive := by
  obtain ⟨f,⟨u,P,h⟩,e⟩ := polynomial_space
  let g (x : ℕ) := if Valid x then f (pair x) else 1
  refine ⟨g,?_,?_⟩
  · have test : Test raw Valid := format_test (Can.tag (Γ := raw))
    apply test.branch
    · refine ⟨u,P,?_⟩
      intro x
      have w := h (pair x.val)
      have k := (Bit.input_length (pair x.val)).1
      change size (pair x.val) < digits (code (pair x.val)) at k
      rw [x.property.rebuild] at k
      change Run (2^P.eval (size (pair x.val))) [] u
          (code (pair x.val)) (f (pair x.val)) at w
      rw [x.property.rebuild] at w
      change Run (2^P.eval (digits x.val)) [] u x.val (g x.val)
      rw [show g x.val = f (pair x.val) from if_pos x.property]
      exact w.mono (Nat.pow_le_pow_right (by decide) (Bit.growing P k.le))
    · exact (Can.lit 1).congr (fun x => (show g x.val = 1 from if_neg x.property).symm)
  · intro x
    rw [positive_iff]
    have hx : SSE (pair x).1 (pair x).2 ↔ f (pair x) = 0 := e _
    rw [hx]
    by_cases h : Valid x
    · simp [g,h]
    · simp [g,h]

theorem total_machine :
    ∃ (R : Type) (_ : Fintype R) (k : ℕ) (D : Bit.Device R k) (P : Polynomial ℕ),
    ∀ x : ℕ, ∃ t : ℕ, ∃ o : Bit.Point R k,
      Bit.Track D (2^P.eval (digits x)-1) t (D.start x) o ∧
        D.step o = none ∧ (Positive x ↔ o.2 0 = 0) ∧ t < 2^P.eval (digits x) := by
  obtain ⟨f,⟨u,C,v⟩,e⟩ := language
  have b : Small digits (id : ℕ → ℕ) := raw.bound
  have read : Bit.Easy digits [id] digits := (Bit.Easy.here b).log.inc
  obtain ⟨R,q,k,D,P,w⟩ := (Bit.implement u C b read (g := f) v).compute b
  refine ⟨R,q,k,D,P,fun x => ?_⟩
  obtain ⟨t,o,r,y,j,l⟩ := w x
  exact ⟨t,o,r,y,(e x).trans (by rw [j]),l⟩

end WilliamsSSE.Paper.Machine.Binary.Format
end
