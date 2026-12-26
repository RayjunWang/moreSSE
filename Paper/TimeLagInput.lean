import Paper.TimeTriple

/-! # Entry-length polynomial time for delayed and stationary equivalence -/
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
open Finset
variable {k l : ℕ}

theorem triple_read :
    Entries triples (fun x => ints x.1.2) ∧ Entries triples (fun x => ints x.2.1.2) ∧
    Entries triples (fun x => x.2.2) ∧ Brief triples (fun x => x.1.1) ∧
    Brief triples (fun x => x.2.1.1) := by
  have p : Can triples (fun x => write x.1 (write x.2.1 (buffer x.2.2+1))) := .tag
  have e (x : Triple) := write_pos x.2.1 (Nat.succ_pos (buffer x.2.2))
  have q := p.skipSquare e
  have u := p.order e
  have s := q.order (fun _ => Nat.succ_pos _)
  have b : Can triples (fun x => buffer x.2.2) :=
    (q.skipSquare (fun _ => Nat.succ_pos _)).sub (.lit 1)
  exact ⟨p.square e,q.square (fun _ => Nat.succ_pos _),
    Entries.decode (A:=fun x => x.2.2) u s b,u,s⟩

def lagged (x : Triple) := PosLag.Possible x.1.2 x.2.1.2 x.2.2
def stationary (x : Triple) := Stationary.Prescribed x.1.2 x.2.1.2 x.2.2

theorem lag_time : Polytime tripleSize tripleCode (fun x => bit (lagged x)) := by
  obtain ⟨p,q,w,u,s⟩ := triple_read
  exact (p.posLag q w u s).compute.rebase triple_cost

theorem stationary_time : Polytime tripleSize tripleCode (fun x => bit (stationary x)) := by
  obtain ⟨p,q,w,u,s⟩ := triple_read
  exact (p.stationary q w u s).compute.rebase triple_cost

end WilliamsSSE.Paper.Fast
end
