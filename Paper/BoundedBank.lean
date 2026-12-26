import Paper.BoundedLog

/-!
# Primitive recursion for a fixed finite bank of bit stacks
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

theorem bank_primitive {α : Type} [Primcodable α] (f : α → Bank k)
    (h : ∀ i, Primrec fun x => f x i) : Primrec f := by
  apply fin_curry.mpr
  have p : Primrec₂ (fun i x => f x i) := fin_curry₁.mpr h
  exact p.swap

theorem slot (i : Fin (k+1)) : Primrec fun s : Bank k => s i :=
  fin_app.comp Primrec.id (Primrec.const i)

theorem change_slot (i : Fin (k+1)) {f : ℕ → ℕ} (p : Primrec f) :
    Primrec fun s : Bank k => Function.update s i (f (s i)) := by
  apply bank_primitive
  intro j
  by_cases h : j = i
  · subst j
    simpa using (p.comp (slot i))
  · simp only [Function.update_of_ne h]
    exact slot j

theorem initial (k : ℕ) : Primrec fun x => bank k [x] := by
  apply bank_primitive
  intro i
  exact (list_getD 0).comp (list_cons.comp Primrec.id (Primrec.const []))
    (Primrec.const i.val)

theorem top_prim (b : Bool) : Primrec (top b) :=
  nat_add.comp (nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const _)

theorem peek_prim (e : Peek) : Primrec e.eval := by
  cases e with
  | nonempty => exact (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide
  | odd => exact (Primrec.eq.comp (nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 1)).decide
  | more => exact (nat_lt.comp (Primrec.const 1) Primrec.id).decide
  | even => exact (Primrec.eq.comp (nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).decide

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
