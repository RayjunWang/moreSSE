import Paper.TimeSup

/-! # Moment tables at every short index -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest
open Matrix
variable {d D h e m k l : X → ℕ} {z : X → ℤ} {V : ∀ x, PerronTest.Square (k x) ℤ}
variable {u w : X → ℕ → ℤ} {N : X → ℕ}

def Samples (Γ : View X) (u : X → ℕ → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : Y → ℕ},
    Brief Δ i → Signed Δ (fun y => u (v y) (i y))

theorem Samples.pull (p : Samples Γ u) (v : Query Δ Γ) :
    Samples Δ (fun y => u (v y)) := by
  intro Z Θ w i c
  exact p (v.comp w) c

theorem Signed.constant (p : Signed Γ z) : Samples Γ (fun x _ => z x) := by
  intro Y Δ v _ _
  exact p.pull v

theorem Samples.diff (p : Samples Γ u) : Samples Γ (fun x => stepDiff (u x)) := by
  intro Y Δ v i c
  exact (p v (c.add (.lit 1))).sub (p v c)

theorem Samples.table (p : Samples Γ u) (q : Brief Γ k) (r : Brief Γ l) :
    Entries Γ (fun x => PerronTest.table (u x) (l x) (k x)) := by
  intro Y Δ v i j c t
  have h := q.pull v
  exact p.diff v ((r.pull v).add ((c.brief h).add (t.brief h)))

theorem Samples.advance (p : Samples Γ u) (q : Brief Γ k) :
    Entries Γ (fun x => PerronTest.advance (u x) (k x)) :=
  (p.table q (.lit 1)).mul ((p.table q (.lit 0)).adj q) q

end WilliamsSSE.Paper.Fast
end
