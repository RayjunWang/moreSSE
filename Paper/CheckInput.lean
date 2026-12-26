import Paper.DeliveryFiltered
import Paper.RegisterModulus
import Paper.RatioSignCell
import Paper.PrescribePrimitive

/-! # Input size and elementary tests for the verifier -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}

structure Data (Γ : View X) {m : X → ℕ} (A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ)
    (η : X → ℕ) : Prop where
  order : Can Γ m
  dim : Short Γ m
  bits : Can Γ η
  width : Short Γ η
  table : Entries Γ (fun x => ints (A x))
  bound : ∀ x i j, A x i j ≤ 2^η x

theorem Data.pull (a : Data Γ A η) (v : Query Δ Γ) :
    Data Δ (fun y => A (v y)) (fun y => η (v y)) :=
  ⟨a.order.pull v,a.dim.pull v,a.bits.pull v,a.width.pull v,a.table.pull v,fun _ => a.bound _⟩

theorem Data.height (a : Data Γ A η) (x : X) :
    Linear.Height (ints (A x)) (2^η x) := StableOrder.scaled_input (a.bound x)

theorem periodAccess (a : Can Γ n) (s : Short Γ n) :
    Can Γ fun x => Linear.period (n x) :=
  ((a.add (.lit 1)).factorial (s.add (.const 1))).mul (a.add (.lit 1))

theorem signDelay (a : Can Γ n) (s : Short Γ n) (b : Can Γ η) (q : Short Γ η) (r : Can Γ u) :
    Can Γ fun x => RatioSign.delay (n x) (2^η x) (u x) := by
  have e := ((a.mul ((Can.lit 2).power b q)).add (.lit 1)).power (a.mul a) (s.mul s)
  exact ((r.add r).add (.lit 1)).mul ((e.mul e).power (.lit 2) (.const 2))

theorem Entries.magnitude (t : Entries Γ U) : Entries Γ (fun x => mag (U x)) := by
  intro Y Δ v i j a b
  exact (Signed.natural (t v a b).abs).congr (fun _ => Int.natCast_natAbs _)

theorem Entries.height (p : Entries Γ U) (a : Can Γ m) (b : Can Γ n) :
    ∃ c, Can Γ c ∧ ∀ x, Linear.Height (U x) (2^c x) := by
  obtain ⟨c,h,z⟩ := p.width a b
  refine ⟨c,h,fun x i j => ?_⟩
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (z x i j).le

theorem Test.guard {P Q : X → Prop} (p : Test Γ P)
    (q : Test (Γ.sub P) fun y => Q y) : Test Γ (fun x => P x ∧ Q x) := by
  refine p.by_cases (q.congr fun y => (and_iff_right y.property).symm) ?_
  exact (Test.const False).congr fun y => (iff_false_intro (fun h => y.property h.1)).symm

end WilliamsSSE.Paper.Machine
end
