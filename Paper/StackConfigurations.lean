import Paper.StackDecision

/-! # The elementary configuration count for an ordinary deterministic machine -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit

/-- Fixed input of length n with two endmarkers, r work tapes of at
most s cells each, alphabet size b and q control states. -/
abbrev Config (q n r s b : ℕ) :=
  Fin q × Fin (n+2) × (Fin r → Fin s × (Fin s → Fin b))

theorem cardinal (q n r s b : ℕ) :
    Fintype.card (Config q n r s b)=q*(n+2)*(s*b^s)^r := by
  simp [Config,Nat.mul_assoc]

theorem config_limit (q n r s b : ℕ) :
    q*(n+2)*(s*b^s)^r ≤ 2^(q+n+2+r*(s+b*s)) := by
  rw [Nat.add_assoc q n 2,pow_add,pow_add,Nat.mul_comm r _,pow_mul,
    pow_add (2:ℕ) s (b*s),pow_mul]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) _)

/-- The last configuration in the trace is the first halt. -/
theorem no_repeat {Y : Type} {t : ℕ} (next : Y → Option Y) (v : ℕ → Y)
    (run : ∀ i, i<t → next (v i)=some (v (i+1))) (halt : next (v t)=none)
    (i j : ℕ) (h : i≤t) (k : j≤t) (e : v i=v j) : i=j := by
  suffices ∀ d i j, d+i=t → j≤t → v i=v j → i=j from
    this (t-i) i j (by omega) k e
  intro d
  induction d with
  | zero =>
    intro i j a b r
    have w : i=t := by omega
    subst i
    by_contra ne
    have g := run j (by omega)
    rw [← r,halt] at g
    contradiction
  | succ d ih =>
    intro i j a b r
    have g := run i (by omega)
    have l : j<t := by
      by_contra ne
      rw [r,show j=t by omega,halt] at g
      contradiction
    rw [r,run j l] at g
    exact Nat.succ.inj (ih (i+1) (j+1) (by omega) l (Option.some.inj g.symm))

theorem config_time {q n r s b t : ℕ} (next : Config q n r s b → Option (Config q n r s b))
    (v : ℕ → Config q n r s b) (run : ∀ i, i<t → next (v i)=some (v (i+1)))
    (halt : next (v t)=none) :
    t < q*(n+2)*(s*b^s)^r ∧ q*(n+2)*(s*b^s)^r ≤ 2^(q+n+2+r*(s+b*s)) := by
  have h : Function.Injective (fun i : Fin (t+1) => v i.val) :=
    fun i j e => Fin.ext (no_repeat next v run halt i j
      (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e)
  have w := Fintype.card_le_of_injective _ h
  rw [Fintype.card_fin,cardinal] at w
  exact ⟨w,config_limit ..⟩

end Bit

end WilliamsSSE.Paper.Machine
end
