import Paper.JourneyEndpoint

/-! # Tests for endpoints and reachability -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m d r k l u v b c h : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {i j : ∀ x, Point (m x) (b x)}

variable {p : Prop} {Q : Goal} {F : ∀ x, Board (m x)}

def Checkable (Q : Goal) :=
  ∀ {X : Type} {Γ : View X} {m : X → ℕ} {F : ∀ x, Board (m x)},
    Qty Γ m → Entries Γ F → Test Γ fun x => Q _ (F x)

theorem Qty.valid (a : Qty Γ m) (z : Qty Γ b) (f : Entries Γ F) (p : Prop)
    (w : Checkable Q) {r : ∀ x, Fin (m x+1)} (c : Index Γ r)
    (u : Named Γ (fun x => keys (m x) (b x)) i)
    (v : Named Γ (fun x => keys (m x) (b x)) j) :
    Test Γ (fun x => Valid p Q (F x) (r x) (i x) (j x)) := by
  have e (x : X) : (r x).val ≤ m x := Nat.le_of_lt_succ (r x).isLt
  have d := (a.dest z v).leading e
  have h := (a.dest z u).test f a.can a.can
  have t := (a.dest z v).test (pad_reads e c.can d) a.can a.can
  have g := (a.edges z p).reachable (a.size z) u v
  exact h.and (t.and (g.and (w ⟨c.can,a.short.mono e⟩ d)))

theorem Qty.ids (a : Qty Γ m) (z : Qty Γ b) :
    Can Γ (fun x => (Journey.ids (m x) (b x)).size) :=
  (a.can.add (.lit 1)).mul ((a.size z).mul (a.size z))

theorem Qty.probe (a : Qty Γ m) (z : Qty Γ b) (f : Entries Γ F) (p : Prop)
    (w : Checkable Q) {t : ∀ x, Candidate (m x) (b x)}
    (e : Named Γ (fun x => Journey.ids (m x) (b x)) t) :
    Test Γ fun x => Valid p Q (F x) (t x).1 (t x).2.1 (t x).2.2 := by
  let k := fun x => keys (m x) (b x)
  have c := Named.split (A:=fun x => Numbers.fin (m x+1)) (B:=fun x => (k x).pair (k x))
    e ((a.size z).mul (a.size z))
  have h := Named.split (A:=k) (B:=k) c.2 (a.size z)
  exact a.valid z f p w c.1 h.1 h.2

end Journey

end WilliamsSSE.Paper.Machine
end
