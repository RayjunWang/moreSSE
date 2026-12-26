import Paper.TimePrimitiveTest
import Paper.TimeLagInput

/-! # Polynomial time for the primitive signed test and its level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams.PositiveDelay
namespace Stair
variable {m k l r i N : X → ℕ} {F : ∀ x, Pivot.Z (m x) (m x)}
  {G : ∀ x, Pivot.Z (n x) (n x)} {U : ∀ x, Pivot.Z (m x) (n x)}
  {h : ∀ x, 0<N x} {C D : ∀ x, Frame (m x)}
open WilliamsSSE.Signed (Mat)
variable {A : ∀ x, Mat (m x) (m x)} {B : ∀ x, Mat (n x) (n x)}

theorem size_log (n : ℕ) : n.size-1=Nat.log 2 n := by
  by_cases h : n=0
  · simp [h]
  have w := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1<2) n)
  have r := Nat.log_lt_of_lt_pow h (Nat.lt_size_self n)
  omega

theorem level_time (p : Brief Γ m) :
    Brief Γ fun x => Prescription.compareLevel (m x) := by
  have r := (p.mul p).add (p.mul p)
  have t := (r.can.sizeBrief.sub (.lit 1)).congr fun _ => size_log _
  exact ((Brief.lit 2).mul (t.add (.lit 4))).mul ((Brief.lit 2).mul r)

theorem result_time (p : Entries Γ fun x => ints (A x)) (o : Entries Γ fun x => ints (B x))
    (q : Entries Γ U) (a : Brief Γ m) (b : Brief Γ n) (r : Brief Γ l) (d : Brief Γ N) :
    Test Γ fun x => result (A x) (B x) (U x) (l x) (N x) := by
  unfold result
  apply Test.by_cases ((Can.lit 0).lt d.can)
  · let w := Query.incl Γ (fun x => 0<N x)
    have h : ∀ y, 0<N (w y) := fun y => y.property
    have u := (p.pull w).endpoint (a.pull w) (d.pull w) h
    have v := (o.pull w).endpoint (b.pull w) (d.pull w) h
    have z := total_time (p.pull w) (o.pull w) (q.pull w)
      (a.pull w) (b.pull w) (r.pull w) (d.pull w) h
    exact (((u.sub v).add z).member (p.pull w) (a.pull w) (d.pull w)).congr
      fun y => by rw [dif_pos y.property];rfl
  exact (Test.const True).congr fun y => by rw [dif_neg y.property]

theorem primitive_time (p : Entries Γ fun x => ints (A x))
    (o : Entries Γ fun x => ints (B x)) (q : Entries Γ U) (a : Brief Γ m) (b : Brief Γ n) :
    Test Γ fun x => primitive (A x) (B x) (U x) :=
  result_time p o q a b (a.lag b (q.bitBound a b)) (level_time a)

end Stair

end WilliamsSSE.Paper.Fast
end
