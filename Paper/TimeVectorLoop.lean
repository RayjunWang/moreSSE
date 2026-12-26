import Paper.TimeValues

/-! # Iterated computation of an integer vector -/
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
variable {m : X → ℕ} {u : ∀ x, Fin (m x) → ℤ} {r : X → ℤ}

theorem Values.iterate {w : ∀ x, ℕ → Fin (m x) → ℤ}
    (p : Brief Γ a) (t : Brief Γ m) (z : Values Γ fun x => w x 0)
    (q : Small Γ.size b) (e : ∀ x l, l≤a x → ∀ i, (w x l i).natAbs ≤ b x)
    (s : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ},
      Brief Δ l → (∀ y, l y < a (v y)) → Values Δ (fun y => w (v y) (l y)) →
      Values Δ (fun y => w (v y) (l y+1))) :
    Values Γ (fun x => w x (a x)) := by
  apply Values.decode t
  refine p.iterate (u:=fun x l => vector (w x l)) (z.build t) ?_ ?_
  · intro Y o l d
    exact bounded_values (u:=fun y => w (o y) (l y)) (t.short.after o) (q.after o)
      (fun y => e _ _ (d y))
  intro Y Δ v l k h r
  exact (s v k h (Values.decode (t.pull v) r)).build (t.pull v)

theorem Values.limit (p : Values Γ u) (t : Brief Γ m) :
    ∃ a, Short Γ a ∧ ∀ x i, (u x i).natAbs ≤ 2^a x :=
  short_width (u:=fun x i => (u x i).natAbs)
    (p (origin t.can) (Query.slot t.can)).abs.bound

theorem Values.congr {w : ∀ x, Fin (m x) → ℤ} (p : Values Γ u)
    (h : ∀ x, u x = w x) : Values Γ w := funext h ▸ p

end WilliamsSSE.Paper.Fast
end
