import Paper.StackProgram

/-! # Selecting an arithmetic result with a computed index -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

inductive Menu (n : X → ℕ) (s : List (X → ℕ)) : (X → List ℕ) → Prop
  | nil : Menu n s fun _ => []
  | cons {f : X → ℕ} {t} (h : Easy n s f) (v : Menu n s t) :
      Menu n s fun x => f x::t x

theorem Menu.read {t : X → List ℕ} (h : Menu n s t) (p : Easy n s f) :
    Easy n s fun x => (t x)[f x]?.getD 0 := by
  induction h generalizing f with
  | nil => exact (Easy.lit 0).congr fun _ => by simp
  | cons a _ ih =>
    apply (p.ite a (ih p.dec)).congr
    intro x
    cases f x <;> simp

theorem Easy.operation (p : Easy n s a) (q : Easy n s b)
    (i : Easy n s f) (v : Easy n s g) :
    Easy n s fun x => Bit.operation (f x) (a x) (b x) (g x) := by
  have h : Menu n s (fun x => [a x+b x,a x-b x,a x*b x,a x/b x,a x%b x,
      min (a x^b x) (g x),Nat.pair (a x) (b x),(a x).unpair.1,(a x).unpair.2]) :=
    .cons (p.add q) (.cons (p.sub q) (.cons (p.mul q) (.cons (p.div q)
      (.cons (p.mod q) (.cons (p.cap q v) (.cons (p.pair q) (.cons p.left
        (.cons p.right .nil))))))))
  exact h.read i

end Bit

end WilliamsSSE.Paper.Machine
end
