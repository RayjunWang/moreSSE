import Paper.RegisterTicket

/-! # A common integer denominator per step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Address (Label Node tuple matrix)
open Forms (rational)
variable {s n N d : ℕ} {w : Option (Fin s) → ℤ} {u v : Node s n N}
variable {t : Ticket n N}

namespace Ticket

def down (t : Ticket n N) (d : ℕ) := (d:ℤ) • first t
def up (t : Ticket n N) (d : ℕ) := if t.2.1=0 then (d:ℤ) • second t else second t

def fwd (t : Ticket n N) (d : ℕ) := if t.1=0 then down t d else up t d
def rev (t : Ticket n N) (d : ℕ) := if t.1=0 then up t d else down t d

theorem up_eq (h : 0<d) :
    rational n (up t d) = (d:ℚ) • Local.divide (scale t d) (second t) := by
  unfold up scale Local.divide
  split
  · rw [Local.scaled,Nat.cast_one,inv_one,one_smul]
  rw [smul_inv_smul₀ (show (d:ℚ)≠0 by positivity)]

theorem forward (h : 0<d) :
    rational n (fwd t d)=(d:ℚ) • go t d := by
  unfold fwd go
  split
  · exact Local.scaled ..
  exact up_eq h

theorem backward (h : 0<d) :
    rational n (rev t d)=(d:ℚ) • back t d := by
  unfold rev back
  split
  · exact up_eq h
  exact Local.scaled ..

theorem linked : Search.edges (Address.graph w d n N) u v ↔ ∃ a, ok a w d u v := by
  rw [Address.graph_iff]
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨t,e,_,_⟩ := realize h
    exact ⟨t,e⟩
  rintro ⟨t,h⟩
  exact ⟨_,_,adj h⟩

def chosen (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) :=
  (tickets n N).select (blank n N) (fun t => ok t w d u v)

theorem chosen_ok (h : Search.edges (Address.graph w d n N) u v) :
    ok (chosen w d u v) w d u v :=
  ((tickets n N).select_spec (blank n N) (linked.mp h)).1
end Ticket

end WilliamsSSE.Paper.Machine
end
