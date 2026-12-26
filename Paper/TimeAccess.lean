import Paper.TimeDigits

/-! # Direct access to variable-length fields -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open ShortLag (digits)
open Machine.Binary
open Finset

theorem Can.fieldBody (p : Can Γ f) : Can Γ (fun x => body (f x)) :=
  (p.div p.fieldWidth).div (.lit 2)

theorem Can.head (p : Can Γ f) : Can Γ (fun x => Machine.Binary.head (f x)) :=
  p.fieldBody.mod p.fieldWidth

theorem Can.tail (p : Can Γ f) : Can Γ (fun x => Machine.Binary.tail (f x)) :=
  p.fieldBody.div p.fieldWidth

theorem Can.drop (p : Can Γ f) (q : Brief Γ a) :
    Can Γ (fun x => Machine.Binary.drop (f x) (a x)) := by
  refine q.can.fold q.short (u:=fun x => Machine.Binary.drop (f x)) p
    ⟨_,p.bound,fun x i _ => drop_le (f x) i⟩ ?_
  intro Y Δ v i t e a
  exact a.tail

theorem Can.field {u : ∀ x, Fin (n x) → ℕ} {k : ∀ x, Fin (n x)}
    (p : Can Γ (fun x => encode (u x) (f x))) (h : Brief Γ n) (q : Index Γ k) :
    Can Γ (fun x => u x (k x)) :=
  (p.drop (q.brief h)).head.congr fun _ => head_encode ..

end WilliamsSSE.Paper.Fast
end
