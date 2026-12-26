import Paper.RegisterImplicit
import Paper.RouteLength

/-! # The integral label of a single move or stay -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Address (Label Node tuple matrix)
open Forms (rational)
variable {s n N d : ℕ} {w : Option (Fin s) → ℤ} {u v : Node s n N}
open Address (vertices)
open Routes

theorem divide_product {A B : Board n} {k : ℕ} :
    Local.divide (k*d) (A*B) = Local.divide k A * Local.divide d B := by
  simp only [Local.divide,map_mul,Nat.cast_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_inv]
  rw [mul_comm (k:ℚ)⁻¹]

theorem divide_one (p : 0<d) :
    Local.divide d ((d:ℤ) • (1:Board n)) = 1 := by
  rw [Local.divide,Local.scaled,map_one,inv_smul_smul₀ (show (d:ℚ)≠0 by positivity)]

theorem divide_forward (p : 0<d) (t : Ticket n N) :
    Local.divide d (Ticket.fwd t d) = Ticket.go t d := by
  rw [Local.divide,Ticket.forward p,inv_smul_smul₀ (show (d:ℚ)≠0 by positivity)]

theorem divide_reverse (p : 0<d) (t : Ticket n N) :
    Local.divide d (Ticket.rev t d) = Ticket.back t d := by
  rw [Local.divide,Ticket.backward p,inv_smul_smul₀ (show (d:ℚ)≠0 by positivity)]

def east (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) : Board n :=
  if u=v then (d:ℤ) • 1 else Ticket.fwd (Ticket.chosen w d u v) d

def west (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) : Board n :=
  if u=v then (d:ℤ) • 1 else Ticket.rev (Ticket.chosen w d u v) d

theorem hop (p : 0<d) (h : Search.Next (localStep w d n N) u v) :
    ∃ k ≤ 1, Walk (Local.links w d n N) k (tuple u) (tuple v)
      (Local.divide d (east w d u v)) (Local.divide d (west w d u v)) := by
  unfold east west
  split
  next e =>
    subst v
    rw [divide_one p]
    exact ⟨0,Nat.zero_le _,.idle _⟩
  next e =>
    rw [divide_forward p,divide_reverse p]
    have b := Ticket.chosen_ok (h.resolve_left e)
    exact ⟨1,le_rfl,.atom (e:=⟨_,_,_,_⟩) (Local.links_mem.mpr (Ticket.adj b))⟩

end WilliamsSSE.Paper.Machine
end
