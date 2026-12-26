import Paper.TimeSignPivot

/-! # Polynomial-time subgroup membership, including a trivial truncation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.PositiveDelay Matrix Finset WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open Machine (toggleEntry)
open Sweep
variable {m k l : X → ℕ} {E : ∀ x, Mat (m x) (m x)}
  {C : ∀ x, Sweep.Field (n x)} {F H : ∀ x, SG.Vector (n x)}
  {i : ∀ x, Fin (n x)} {j : ∀ x, Fin (n x+1)}

theorem SignTable.run (w : SignTable Γ C) (d : Brief Γ n) :
    SignTable Γ fun x => Sweep.run (C x) (n x) := by
  apply SignTable.read
  refine Entries.iterate (w:=fun x l => signCode (Sweep.run (C x) l))
    d (d.add (.lit 1)) d w.store d.short (fun _ _ _ => sign_bound _) ?_
  intro Y Δ v l s e u
  have t : Index Δ (n:=fun y => n (v y)) fun y => ⟨l y,e y⟩ := s.can
  have w' : SignTable Δ (fun y => Sweep.run (C (v y)) (l y)) := SignTable.read u
  exact (w'.update (d.pull v) t).store.congr
    fun y => by rw [Sweep.run.eq_2,dif_pos (e y)]

theorem Colors.member (p : Colors Γ F) (w : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ n) :
    Test Γ fun x => F x ∈ SG.group (E x) (n x) := by
  have t := (SignTable.initial p w a d).run d
  have u : Index Γ fun x => Fin.last (n x) := d.can
  refine (Colors.eq d (t.get u) .zero).congr fun x => ?_
  exact ((seed_test _ _).trans (final_test (seed_binary _ _))).symm

end WilliamsSSE.Paper.Fast
end
