import Paper.TimeShift

/-! # A common modulus and the two-ideal invariant for clearing -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {N q k : ℕ} {h : 0 < N} {x y z : RingAt N}

def cap (N : ℕ) := N.factorial * N.factorial

theorem cap_pos (N : ℕ) : 0 < cap N :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem bound_dvd_cap (i : Fin N) : Residues.bound (i.val+1) ∣ cap N := by
  have g := Nat.dvd_factorial (Nat.succ_pos i.val) i.isLt
  exact mul_dvd_mul g (dvd_trans (radical_dvd _) g)

def High (k : ℕ) (x : RingAt N) : Prop :=
  ∃ u v : RingAt N, x = (cap N : RingAt N) * u + tau N ^ k * v

theorem High.zero (x : RingAt N) : High 0 x := by
  exact ⟨0,x,by simp⟩

theorem High.sub (p : High k x) (q : High k y) : High k (x-y) := by
  obtain ⟨a,b,rfl⟩ := p
  obtain ⟨c,d,rfl⟩ := q
  exact ⟨a-c,b-d,by ring⟩

theorem High.mul (p : High k x) (a : RingAt N) : High k (a*x) := by
  obtain ⟨u,v,rfl⟩ := p
  exact ⟨a*u,a*v,by ring⟩

theorem High.digit (p : High N x) (g : Permitted h x y) : digit h x y = 0 := by
  obtain ⟨u,v,e⟩ := p
  rw [tau_nil,zero_mul,add_zero] at e
  have b : Permitted h 0 y := by rw [Permitted,zero_mul,map_zero]
  rw [← digit_zero h y]
  ext i : 1
  apply uniform h i (bound_dvd_cap i) b g
  · rw [sub_zero]; exact ⟨u,e⟩
  · simp

def residue (h : 0 < N) (x : RingAt N) (i : Fin N) : ℕ :=
  (jet N x i ⟨0,h⟩ % (cap N : ℤ)).toNat

theorem residue_mod (h : 0 < N) (x : RingAt N) (i : Fin N) :
    (residue h x i : ℤ) ≡ jet N x i ⟨0,h⟩ [ZMOD cap N] := by
  unfold residue
  have u : (cap N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (cap_pos N).ne'
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ u)]
  exact Int.mod_modEq _ _

end WilliamsSSE.Paper.Fast
end
