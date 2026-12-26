import Paper.HeadOutput
import Paper.TimeRaw

/-! # Polynomial time including the binary input and all output digits -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Machine.Bit Machine.Bit.Tapes
open ShortLag (digits)
variable {U : Type} {n f g : U → ℕ}

/-- A fixed finite controller on a one-way binary input and initially blank
four-symbol work tapes. The head bound applies throughout the computation.
The entire result can be recovered from the cells on the first tape. -/
def LocalTime (n f g : U → ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (k : ℕ) (D : Program R k) (P : Polynomial ℕ),
    ∀ x, ∃ s, s ≤ P.eval (n x) ∧ ∃ a,
      Path D (s+1) (2*(s+1)) (D.start (stream (f x))) a ∧ D.step a = none ∧
      a.input = [] ∧ (a.work 0).contents = stream (g x) ∧
      (D.answer a.state = true ↔ g x ≠ 0)

theorem Polytime.local_time (h : Polytime n f g)
    (hread : Tiny n (fun x => (stream (f x)).length)) :
    LocalTime n f g := by
  obtain ⟨R,i,k,M,P,w⟩ := h
  obtain ⟨Q,d⟩ := hread
  refine ⟨Control R k,inferInstance,k,positive (Tapes.compile M),Q+P,fun x => ?_⟩
  obtain ⟨v,⟨t,m,b,r⟩,halt,out⟩ := w x
  refine ⟨(stream (f x)).length + t,?_,?_⟩
  · rw [Polynomial.eval_add]
    exact Nat.add_le_add (d x) b
  rw [← out]
  exact output_run r halt

/-- Stream length is exactly the number of bits on the input tape,
including the convention that the stream for zero is empty. -/
def BitTime (f g : U → ℕ) := LocalTime (fun x => (stream (f x)).length) f g

theorem Polytime.on_bits (h : Polytime (fun x => digits (f x)) f g) :
    BitTime f g := by
  apply Polytime.local_time _ Tiny.index
  exact h.rebase ((Tiny.index.add (.const 1)).mono (fun _ => digits_le _))

end WilliamsSSE.Paper.Fast
end
