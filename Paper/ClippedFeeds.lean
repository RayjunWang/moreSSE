import Paper.ClippedOperations

/-!
# Primitive-recursive access to external tapes and a stored row
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]

def PFeed (F : α → Feed) : Prop :=
  Primrec (fun s : α × ℕ × ℕ => F s.1 s.2.1 s.2.2)

variable {F : α → Feed} {g : β → α}

theorem PFeed.read (h : PFeed F) (hg : Primrec g) {i j : β → ℕ}
    (hi : Primrec i) (hj : Primrec j) : Primrec fun x => F (g x) (i x) (j x) :=
  Primrec.comp h (hg.pair (hi.pair hj))

theorem PFeed.along (h : PFeed F) (hg : Primrec g) : PFeed fun x => F (g x) :=
  h.read (hg.comp fst) (fst.comp snd) (snd.comp snd)

theorem PFeed.drop (h : PFeed F) : PFeed fun x => pop (F x) :=
  h.read fst (nat_add.comp (fst.comp snd) (Primrec.const 1)) (snd.comp snd)

theorem PFeed.row (h : PFeed F) {r : α → List ℕ} (hr : Primrec r) :
    PFeed fun x => stack (fun j => (r x).getD j 0) (F x) := by
  let f := fun (s : α × ℕ × ℕ) =>
    if s.2.1 = 0 then (r s.1).getD s.2.2 0 else F s.1 (s.2.1 - 1) s.2.2
  have p : Primrec f :=
    Primrec.ite (Primrec.eq.comp (fst.comp snd) (Primrec.const 0))
      ((list_getD 0).comp (hr.comp fst) (snd.comp snd))
      (h.read fst (nat_sub.comp (fst.comp snd) (Primrec.const 1)) (snd.comp snd))
  apply p.of_eq
  rintro ⟨x, (_|k), j⟩ <;> rfl

def Term.Primitive (p : Term) : Prop :=
  ∀ {X : Type} [Primcodable X] {b a : X → ℕ} {T : X → Feed},
    Primrec b → Primrec a → PFeed T → Primrec fun x => p.clipped (b x) (T x) (a x)

end WilliamsSSE.Paper.Machine
end
