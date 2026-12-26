import Paper.BinaryMatrix

/-! # Length and uniqueness of the binary input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
open ShortLag (digits)
namespace Binary
variable {m k l i j : ℕ} {A B : WilliamsSSE.Square}

abbrev Instances := WilliamsSSE.Square × WilliamsSSE.Square

def size (x : Instances) := ShortLag.size x.1 + ShortLag.size x.2
def code (x : Instances) := push (size x) (write x.1 (write x.2 1))

theorem bounds (x : Instances) : 2^size x ≤ code x ∧ code x < 2^(6*size x+4) := by
  have a := write_bounds x.2 1
  have b := write_bounds x.1 (write x.2 1)
  have h := push_bounds (size x) (write x.1 (write x.2 1))
  constructor
  · have t := (Nat.mul_le_mul_left _ a.1).trans b.1
    rw [Nat.mul_one,← pow_add] at t
    exact t.trans (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h.1)
  · have z := h.2.trans_le (Nat.mul_le_mul_left _
      (b.2.trans (Nat.mul_le_mul_left _ a.2)))
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← pow_add,← pow_add,
      show 1+(1:ℕ)=2 by rfl,← pow_succ] at z
    apply z.trans_le
    apply Nat.pow_le_pow_right (by decide)
    have e : digits (size x) ≤ size x+1 := Nat.succ_le_succ (Nat.log_le_self _ _)
    unfold size at *
    omega

theorem write_injective (t u : ℕ) (e : write A t=write B u) : A=B ∧ t=u := by
  have h : A.1=B.1 := by rw [← order A t,← order B u,e]
  rcases A with ⟨m,P⟩
  rcases B with ⟨n,Q⟩
  change m=n at h
  subst n
  have f : P=Q := by
    ext i j
    exact (entry ⟨m,P⟩ t i j).symm.trans
      ((congrArg (fun y => head (drop (tail y) (Address.pair m (i,j)).val)) e).trans
        (entry ⟨m,Q⟩ u i j))
  subst Q
  exact ⟨rfl,by rw [← skip ⟨m,P⟩ t,← skip ⟨m,P⟩ u,e]⟩

theorem injective : Function.Injective code := by
  intro x y e
  have z := congrArg tail e
  rw [code,code,tail_push,tail_push] at z
  obtain ⟨p,q⟩ := write_injective _ _ z
  exact Prod.ext p (write_injective _ _ q).1

def input : View Instances :=
  ⟨size,code,⟨C 6 * Polynomial.X+C 4,fun x => by
    simp only [eval_add,eval_mul,eval_C,eval_X]
    exact (bounds x).2.le⟩,fun _ => []⟩

end Binary

end WilliamsSSE.Paper.Machine
end
