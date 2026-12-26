import Paper.TimeInspect

/-! # A bounded iteration of the greedy choice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Matrix
open Pivot (Panel)
open Machine.Binary (encode)
variable {m k : X → ℕ} {A : ∀ x, Pivot.Z (m x) (n x)}
  {p : ∀ x, Panel (m x) (n x)}

open Pivot (greedy)

section
variable {m n : ℕ} (A : Pivot.Z m n)

theorem greedy_next (p : Panel m n) (l : ℕ) :
    greedy A p (l+1) = enlarge (greedy A p l) A := by
  induction l generalizing p with
  | zero =>
    rw [greedy,greedy,enlarge]
    cases p.next A <;> rfl
  | succ l ih =>
    conv => lhs; rw [greedy]
    conv => rhs; rw [greedy]
    cases e : p.next A with
    | none => simp [enlarge,e]
    | some a => exact ih (p.grow a)

theorem order_le (l : ℕ) : (greedy A (Panel.empty m n) l).k ≤ l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [greedy_next,enlarge]
    split
    · exact ih.trans (Nat.le_succ _)
    exact Nat.succ_le_succ ih

end

theorem Entries.select (u : Entries Γ A) (r : Brief Γ m) (s : Brief Γ n) :
    Available Γ (fun x => Pivot.select (A x)) := by
  let stage x := greedy (A x) (Panel.empty (m x) (n x))
  apply Available.load (r.short.mono fun x => order_le (A x) (m x))
  refine r.iterate (u:=fun x j => panel (stage x j)) (Available.empty Γ m n).store ?_ ?_
  · intro Y o j t
    have l := r.short.after o
    exact panel_bound (p:=fun y => stage (o y) (j y))
      (l.mono fun y => (order_le _ _).trans (t y)) l (s.short.after o)
  intro Y Δ v i c _ h
  have w := Available.load (p:=fun y => stage (v y) (i y))
    (c.short.mono fun y => order_le _ _) h
  refine (w.enlarge (u.pull v) (r.pull v) (s.pull v)).congr fun y => ?_
  exact congrArg panel (greedy_next _ _ _).symm

end WilliamsSSE.Paper.Fast
end
