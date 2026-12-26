import Paper.TimePencil

/-! # Polynomial running time of dyadic localization -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest
open Matrix Williams.PositiveDelay
variable {I : X → Type} {D : Labels Γ I} {A : ∀ x, Matrix (I x) (I x) ℕ}
  {z : X → ℤ} {k m t h L : X → ℕ}
variable [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]

theorem bisect_size {J : Type} [Fintype J] [DecidableEq J] (B : Matrix J J ℕ)
    (c l : ℕ) : bisect B c l+c≤2^l*c := by
  induction l with
  | zero => simp [bisect]
  | succ l ih =>
    rw [bisect,pow_succ,mul_right_comm _ 2 c]
    split <;> omega

theorem Table.root (p : Table D fun x => ints (A x)) (q : Can Γ m) (r : Brief Γ k) :
    Can Γ fun x => bisect (A x) (m x) (k x) := by
  refine r.can.fold r.short (u:=fun x => bisect (A x) (m x))
    ((Can.lit 0).congr fun _ => (bisect.eq_1 ..).symm)
    ⟨_,r.short.bound.mul q.bound,?_⟩ ?_
  · intro x i h
    exact ((Nat.le_add_right ..).trans (bisect_size _ _ _)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
  intro Y Δ v i t e a
  have b : Brief Δ i := ⟨t,(r.short.pull v).mono fun y => (e y).le⟩
  have c := (Can.lit 2).mul a
  have f := c.add (q.pull v)
  exact (((p.pull v).above f (b.add (.lit 1)).exp).ite c f).congr fun y =>
    (bisect.eq_2 ..).symm

end WilliamsSSE.Paper.Fast
end
