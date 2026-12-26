import Paper.TimeLagInput
import Paper.ScanExact
import Paper.SymbolProduct
import Paper.SymbolOne

/-! # The lower shift representation of truncated integer polynomials -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {N q k : ℕ} {h : 0 < N} {x y z : RingAt N}

def lower (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => if i.val = j.val+1 then 1 else 0

theorem lower_apply (i j : Fin N) :
    lower N i j = if i.val = j.val+1 then 1 else 0 := rfl

theorem lower_pow (k : ℕ) (i j : Fin N) :
    (lower N ^ k) i j = if i.val = j.val+k then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ,mul_apply]
    by_cases e : j.val+1 < N
    · rw [sum_eq_single (⟨j.val+1,e⟩ : Fin N)]
      · rw [ih,lower_apply,if_pos rfl,mul_one]
        simp only [show j.val+1+k=j.val+k.succ by omega]
      · intro a _ ne
        rw [lower_apply,if_neg (fun u => ne (Fin.ext u)),mul_zero]
      · simp
    · rw [if_neg (by omega), sum_eq_zero]
      intro a _
      rw [lower_apply,if_neg (by omega),mul_zero]

theorem lower_nil (N : ℕ) : (lower N)^N = 0 := by
  ext i j
  rw [lower_pow,if_neg (by omega),Matrix.zero_apply]

def jet (N : ℕ) : RingAt N →+* Matrix (Fin N) (Fin N) ℤ :=
  Ideal.Quotient.lift _ (Polynomial.aeval (R:=ℤ) (lower N)).toRingHom (by
    intro p e
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp e
    rw [map_mul,map_pow]
    change (Polynomial.aeval (R:=ℤ) (lower N) Polynomial.X)^N * _ = _
    rw [aeval_X,lower_nil,zero_mul])

theorem jet_tau (N : ℕ) : jet N (tau N) = lower N := by
  unfold jet tau reduce
  rw [Ideal.Quotient.lift_mk]
  exact Polynomial.aeval_X _

theorem lower_mul (A : Matrix (Fin N) (Fin N) ℤ) (h : 0 < N) (i : Fin N) :
    (lower N ^ i.val * A) i ⟨0,h⟩ = A ⟨0,h⟩ ⟨0,h⟩ := by
  rw [mul_apply,sum_eq_single (⟨0,h⟩ : Fin N)]
  · simp [lower_pow]
  · intro a _ ne
    rw [lower_pow,if_neg (by intro e;apply ne;ext;simp;omega),zero_mul]
  · simp

theorem jet_aug (h : 0 < N) (x : RingAt N) :
    jet N x ⟨0,h⟩ ⟨0,h⟩ = aug h x := by
  have e : tau N ∣ x - (aug h x : RingAt N) := by
    rw [← aug_ideal h,map_sub,map_intCast,Int.cast_id,sub_self]
  obtain ⟨v,hv⟩ := e
  have u := congrArg (fun z => jet N z ⟨0,h⟩ ⟨0,h⟩) hv
  simp only [map_sub,map_intCast,Matrix.sub_apply,Matrix.intCast_apply,
    Int.cast_id,map_mul,jet_tau,mul_apply,lower_apply,Nat.zero_ne_add_one,
    if_false,zero_mul,sum_const_zero] at u
  exact sub_eq_zero.mp u

theorem jet_coeff (h : 0 < N) (x : RingAt N) (i : Fin N) :
    jet N (tau N ^ i.val * x) i ⟨0,h⟩ = aug h x := by
  rw [map_mul,map_pow,jet_tau,lower_mul,jet_aug]

end WilliamsSSE.Paper.Fast
end
