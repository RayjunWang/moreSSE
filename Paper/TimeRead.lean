import Paper.TimeOrbit
import Paper.BinaryMatrix

/-! # Polynomial-time decoding of the self-delimiting square matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams.PositiveDelay
open Machine.Binary
open ShortLag (digits)
variable {A : X → WilliamsSSE.Square} {t : X → ℕ}

def binary (c : X → ℕ) : View X :=
  ⟨fun x => digits (c x),c,⟨Polynomial.X,fun x => by rw [eval_X];exact (fits _).le⟩⟩

theorem write_pos (B : WilliamsSSE.Square) {c : ℕ} (z : 0<c) : 0<write B c :=
  (Nat.mul_pos (Nat.pow_pos (by decide : 0<(2:ℕ))) z).trans_le (write_bounds B c).1

theorem Can.order (p : Can Γ fun x => write (A x) (t x)) (e : ∀ x, 0<t x) :
    Brief Γ fun x => (A x).1 := by
  refine ⟨p.head.congr fun _ => Machine.Binary.order _ _,p.length.mono (fun x => ?_)⟩
  have h := (Nat.le_mul_of_pos_right _ (e x)).trans (write_bounds (A x) (t x)).1
  have a := ShortLag.order (A x)
  rw [Fintype.card_fin] at a
  exact a.trans (Nat.lt_size.mpr h).le

theorem Can.skipSquare (p : Can Γ fun x => write (A x) (t x)) (e : ∀ x, 0<t x) :
    Can Γ t :=
  (p.tail.drop ((p.order e).mul (p.order e))).congr fun _ => Machine.Binary.skip ..

theorem Can.square (p : Can Γ fun x => write (A x) (t x)) (e : ∀ x, 0<t x) :
    Entries Γ fun x => ints (A x).2 := by
  intro Y Δ v i j a b
  have h := (p.order e).pull v
  have z := (grid_known h h a b).index.brief (h.mul h)
  have r := ((p.pull v).tail.drop z).head
  exact Signed.natural (r.congr (fun y => entry (A (v y)) (t (v y)) (i y) (j y)))

end WilliamsSSE.Paper.Fast
end
