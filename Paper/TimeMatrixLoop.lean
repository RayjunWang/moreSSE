import Paper.TimeBuffer

/-! # Iteration with a bound on intermediate matrix entries -/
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
open Matrix
variable {m k : X → ℕ} {A B : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
variable {H : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℤ}

theorem Entries.iterate {w : ∀ x, ℕ → Matrix (Fin (m x)) (Fin (n x)) ℤ}
    (p : Brief Γ a) (r : Brief Γ m) (t : Brief Γ n) (z : Entries Γ fun x => w x 0)
    (q : Short Γ b) (e : ∀ x l, l≤a x → Pivot.Small (b x) (w x l))
    (s : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ},
      Brief Δ l → (∀ y, l y < a (v y)) → Entries Δ (fun y => w (v y) (l y)) →
      Entries Δ (fun y => w (v y) (l y+1))) :
    Entries Γ (fun x => w x (a x)) := by
  apply Entries.decode r t
  refine p.iterate (u:=fun x l => buffer (w x l)) (z.build r t) ?_ ?_
  · intro Y o l d
    exact bounded_buffer (A:=fun y => w (o y) (l y)) (r.short.after o) (t.short.after o)
      (q.after o) (fun y => e _ _ (d y))
  intro Y Δ v l k h b
  exact (s v k h (Entries.decode (r.pull v) (t.pull v) b)).build (r.pull v) (t.pull v)

theorem Entries.pow (p : Entries Γ H) (q : Brief Γ k) (t : Brief Γ n) :
    Entries Γ (fun x => H x ^ k x) := by
  obtain ⟨b,w,e⟩ := p.limit t t
  refine Entries.iterate (w:=fun x j => H x ^ j) q t t ?_ ((t.short.add w).mul q.short)
    (fun x l a => ((e x).pow l).weaken (Nat.mul_le_mul_left _ a)) ?_
  · exact Entries.one.congr fun x => (pow_zero _).symm
  intro Y Δ v l h _ z
  exact (z.mul (p.pull v) (t.pull v)).congr fun _ => (pow_succ ..).symm

end WilliamsSSE.Paper.Fast
end
