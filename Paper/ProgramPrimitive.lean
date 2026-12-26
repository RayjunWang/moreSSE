import Paper.ClippedPrimitive

/-!
# Certified bounded-register computations are primitive recursive on effective inputs
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem eval_primitive (p : Polynomial ℕ) {f : α → ℕ} (hf : Primrec f) :
    Primrec fun x => p.eval (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q h k => exact (nat_add.comp h k).of_eq fun x => (Polynomial.eval_add ..).symm
  | monomial n c =>
    exact (nat_mul.comp (Primrec.const c) (raise_prim.comp hf (Primrec.const n))).of_eq
      fun x => (Polynomial.eval_monomial ..).symm

theorem Can.primitive {Γ : View α} {f : α → ℕ} (h : Can Γ f)
    (s : Primrec Γ.size) (t : Primrec Γ.tag) {F : α → Feed} (e : PFeed F)
    (he : ∀ x, Extends (Γ.env x) (F x)) : Primrec f := by
  obtain ⟨u,p,r⟩ := h
  exact (u.primitive (eval_primitive p s) t e).of_eq fun x => (r x).agrees (he x)

end WilliamsSSE.Paper.Machine
end
