import Paper.TimeRouteClass

/-! # A linear-length binary format for signed bipartite letters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.PositiveDelay Matrix Finset
open Machine.Binary
open ShortLag (digits)
namespace Route
variable {w : X → Letter} {h : ∀ x, 0<n x}

def Letter.code (s : Letter) :=
  Nat.pair (Nat.pair (2^s.rows) (2^s.cols))
    (Nat.pair (buffer s.R) (Nat.pair (buffer s.S) s.back.toNat))

def Letter.size (s : Letter) := s.rows + s.cols + matrixSize s.R + matrixSize s.S + 2

theorem digits_pair (i j : ℕ) : digits (Nat.pair i j) ≤ 2*(digits i + digits j) := by
  apply digit_bound ((Nat.pair_lt_max_add_one_sq ..).trans_le ?_) (by unfold digits;omega)
  rw [Nat.mul_comm 2,pow_mul]
  apply Nat.pow_le_pow_left
  have u := (fits i).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (digits j)))
  have t := (fits j).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ (digits i)))
  omega

theorem digits_unary (m : ℕ) : digits (2^m) = m+1 := by
  rw [digits_eq,if_neg (Nat.pow_pos (by decide)).ne',Nat.size_pow]

theorem digits_buffer {k l : ℕ} (M : Pivot.Z k l) :
    digits (buffer M) ≤ 18*matrixSize M+3*k+1 :=
  digit_bound ((Nat.lt_of_succ_le (buffer_bound M)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) (Nat.succ_pos _)

theorem Letter.cost (s : Letter) : digits s.code ≤ 144*s.size := by
  have p := digits_pair (2^s.rows) (2^s.cols)
  rw [digits_unary,digits_unary] at p
  have t : digits s.back.toNat = 1 := by cases s.back <;> rfl
  have z := digits_pair (buffer s.S) s.back.toNat
  have a := digits_buffer s.S
  have b := digits_buffer s.R
  have q := digits_pair (buffer s.R) (Nat.pair (buffer s.S) s.back.toNat)
  unfold code size
  apply (digits_pair ..).trans
  omega

theorem unpair_eq {a b c d : ℕ} (e : Nat.pair a b=Nat.pair c d) :
    a=c ∧ b=d := by
  have t := congrArg Nat.unpair e
  simpa only [Nat.unpair_pair,Prod.mk.injEq] using t

theorem unary_eq {a b : ℕ} (e : (2:ℕ)^a=2^b) : a=b :=
  Nat.succ.inj ((Nat.size_pow (n:=a)).symm.trans ((congrArg Nat.size e).trans Nat.size_pow))

theorem Letter.injective : Function.Injective Letter.code := by
  rintro ⟨m,n,R,S,b⟩ ⟨k,l,T,U,c⟩ h
  obtain ⟨e,t⟩ := unpair_eq h
  obtain ⟨a,f⟩ := unpair_eq e
  have d : m=k := unary_eq a
  have u : n=l := unary_eq f
  subst k l
  obtain ⟨w,r⟩ := unpair_eq t
  obtain ⟨z,q⟩ := unpair_eq r
  have g : R=T := buffer_injective w
  have y : S=U := buffer_injective z
  have j : b=c := by cases b <;> cases c <;> first | rfl | contradiction
  subst T U c
  rfl

end Route

end WilliamsSSE.Paper.Fast
end
