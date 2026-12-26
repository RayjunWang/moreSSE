import Paper.TapeBranch

/-! # Repeatedly executing a fixed body until the first stack is empty -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

inductive Trail (f : Y → X) (u v : List (Y → ℕ)) (x : X) :
    List ℕ → List ℕ → Prop
  | stop (l) : Trail f u v x l l
  | take (y : Y) (e : f y = x) (w : get (atX u y) 0 ≠ 0) {l}
      (h : Trail f u v x (atX v y) l) : Trail f u v x (atX u y) l

variable {o : Y → X} {u v : List (Y → ℕ)} {x : X} {a₁ a₂ a₃ : List ℕ}

theorem Trail.join (h : Trail o u v x a₁ a₂) (w : Trail o u v x a₂ a₃) :
    Trail o u v x a₁ a₃ := by
  induction h with
  | stop => exact w
  | take y e z _ ih => exact .take y e z (ih w)

theorem Trail.exec (j : Trail o u v x a₁ a₂) {p : Cmd}
    (h : ∀ y, o y=x → Exec m p (atX u y) (atX v y))
    (b : get a₂ 0=0) : Exec m (.loop 0 .nonempty p) a₁ a₂ := by
  induction j with
  | stop => exact .done (by simp [Peek.eval,b])
  | take y e z _ ih => exact .again (decide_eq_true z) (h y e) (ih b)

theorem Work.loop (h : Work (n ∘ o) u v)
    (j : ∀ x, Trail o u v x (atX s x) (atX t x))
    (b : ∀ x, get (atX t x) 0=0) : Work n s t := by
  obtain ⟨p,c,⟨P,w⟩,k⟩ := h
  refine ⟨.loop 0 .nonempty p,fun x => 2^P.eval (n x),⟨P,fun _ => le_rfl⟩,fun x =>
    (j x).exec (fun y e => (k y).mono ?_) (b x)⟩
  subst x
  exact w y

abbrev Stage (d : X → ℕ) := Σ x, Fin (d x)
def base {d : X → ℕ} (y : Stage d) := y.1
def tick {d : X → ℕ} (y : Stage d) : ℕ := y.2.val
def prev {d : X → ℕ} (u : X → ℕ → ℕ) (y : Stage d) := u y.1 y.2.val
def after {d : X → ℕ} (u : X → ℕ → ℕ) (y : Stage d) := u y.1 (y.2.val+1)
def remaining {d : X → ℕ} (y : Stage d) := d y.1-y.2.val

end Bit

end WilliamsSSE.Paper.Machine
end
