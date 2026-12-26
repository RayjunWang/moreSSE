import Paper.FactorFamily

/-! # Explicit bit bounds for the scalar and all representatives -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]

def rateBits (N : ℕ) := 6*N+(2+(N*N*2+(bits N+1)))
def entryBits (N : ℕ) := rateBits N * (6*N) + 1

theorem factorial_size (n : ℕ) : n.factorial ≤ 2^(n*n) := by
  rw [pow_mul]
  exact n.factorial_le_pow.trans (Nat.pow_le_pow_left n.lt_two_pow_self.le n)

theorem limit_size (n : ℕ) : limit n ≤ 2^(bits n+1) := by
  rw [limit,pow_succ]
  have : 0 < 2^bits n := pow_pos (by decide) _
  omega

theorem rate_size (N : ℕ) : rate N ≤ 2^rateBits N := by
  have h : width N ≤ 2^(6*N) := (Nat.sub_le (6*N) N).trans (6*N).lt_two_pow_self.le
  rw [rateBits,pow_add,pow_add,pow_add,rate,piece,pow_mul 2 (N*N) 2]
  apply Nat.mul_le_mul h
  apply Nat.mul_le_mul (by decide : 3 ≤ (2:ℕ)^2)
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (factorial_size N) 2) (limit_size N)

theorem weight_size (hn : 0 < N) (l : i ≤ 6*N) : weight N i ≤ 2^(rateBits N * (6*N)) := by
  have e : 3*piece N ≤ rate N :=
    Nat.le_mul_of_pos_left _ (show 0 < width N by unfold width;omega)
  rw [weight,chunk]
  split
  · rw [← Nat.mul_assoc]
    calc
      _ ≤ rate N * rate N^(i-1) := Nat.mul_le_mul_right _ e
      _ = rate N ^ i := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ rate N ^ (6*N) := Nat.pow_le_pow_right (rate_pos hn) l
      _ ≤ _ := by rw [pow_mul 2 (rateBits N)];exact Nat.pow_le_pow_left (rate_size N) _
  simp

theorem single_size (hn : 0 < N) (i j : Size1 N) :
    baseGraph N i j < 2^entryBits N := by
  have e := weight_size (N:=N) (i:=i.val+1) hn (by rw [← order hn];exact i.isLt)
  have : 0 < 2^(rateBits N*(6*N)) := pow_pos (by decide) _
  rw [entryBits,pow_succ,baseGraph,Renewal.graph,of_apply]
  split_ifs <;> omega

theorem many_size (hn : 0 < N) (i j : Size3 N) :
    system a i j < 2^entryBits N := by
  have e := single_size hn i.1 j.1
  rw [← copy (baseGraph N) i j.1,← rect a hn,Matrix.mul_apply] at e
  have t := Finset.single_le_sum (f:=fun z => system a i z * common N z j.1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simpa [common] using t.trans_lt e

end WilliamsSSE.Paper.Factorial
end
