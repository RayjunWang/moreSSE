import Paper.BinaryInput

/-! # Bounded registers for parsing and advancing through the input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
open ShortLag (digits)
namespace Binary
variable {m k l i j : ℕ} {A B : WilliamsSSE.Square}

theorem width_access (p : Can Γ n) : Can Γ (fun x => width (n x)) := by
  refine p.zero.branch ?_ ?_
  · refine (Can.lit 1).congr fun x => ?_
    simp [width,x.property]
  let i := Query.incl Γ (fun x => ¬n x=0)
  have t := p.pull i
  have a := (Can.lit 2).valuation t.read (fun _ => Nat.prime_two) (fun x => x.property)
  exact (Can.lit 2).power a
    (t.length.mono fun x => (exponent_lt (Nat.pos_of_ne_zero x.property) Nat.prime_two).le)

theorem body_access (p : Can Γ n) : Can Γ fun x => body (n x) :=
  (p.div (width_access p)).div (.lit 2)

theorem head_access (p : Can Γ n) : Can Γ fun x => head (n x) :=
  (body_access p).mod (width_access p)

theorem tail_access (p : Can Γ n) : Can Γ fun x => tail (n x) :=
  (body_access p).div (width_access p)

theorem drop_access (p : Can Γ n) (q : Can Γ a) :
    Can Γ fun x => drop (n x) (a x) :=
  q.fold (u:=fun x i => drop (n x) i) p ⟨_,p.bound,fun _ _ _ => drop_le _ _⟩
    (fun _ _ _ _ c => tail_access c)

variable {D : X → WilliamsSSE.Square} {t : X → ℕ}

theorem order_access (p : Can Γ (fun x => write (D x) (t x))) :
    Can Γ (fun x => (D x).1) :=
  (head_access p).congr fun _ => order _ _

theorem skip_access (p : Can Γ (fun x => write (D x) (t x))) : Can Γ t :=
  (drop_access (tail_access p) ((order_access p).mul (order_access p))).congr fun _ => skip _ _

theorem values (p : Can Γ (fun x => write (D x) (t x))) :
    Entries Γ fun x => ints (D x).2 := by
  intro Y Δ v i j e f
  have u := e.packed f ((order_access p).pull v)
  have q := head_access (drop_access (tail_access (p.pull v)) u.can)
  exact Signed.natural (q.congr (fun y => entry (D (v y)) (t (v y)) (i y) (j y))).read

end Binary

end WilliamsSSE.Paper.Machine
end
