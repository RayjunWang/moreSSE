import Paper.TimeEulerPower

/-! # Euler multiplicities modulo a common annihilator of all sign-gyration coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
open Euler
variable {N M k l : ℕ} {y : A N} {a₀ b₀ : Part y}

def approximation (a : Part y) (i : Fin N) :=
  weightAt (Nat.succ_pos N) a.val y i.succ

theorem part_initial (a : Part y) :
    rest (Nat.succ_pos N) a.val y 1 = a.val := by
  have e : residue (Nat.succ_pos N) a.val ⟨0,Nat.succ_pos N⟩=0 :=
    residue_vanish _ rfl a.clean
  have u : inv 0 y = 1 := by
    have q : Permitted (Nat.succ_pos N) 0 y := by simp [Permitted]
    simpa using q.unit
  rw [rest.eq_2,dif_pos (Nat.succ_pos N),rest,peel,chunk,e,copies,u,sub_zero,one_mul]

theorem part_tail (a : Part y) (i : Fin N) (e : k ≤ N) :
    ∃ b : Part y, b.val = rest (Nat.succ_pos N) a.val y (k+1) ∧
      coord y b i = coord y a i - if i.val < k then (approximation a i:ℤ) else 0 := by
  induction k with
  | zero => exact ⟨a,(part_initial a).symm,by simp⟩
  | succ k ih =>
    obtain ⟨b,t,r⟩ := ih (by omega)
    let j : Fin N := ⟨k,e⟩
    refine ⟨b - approximation a j • Euler.basis y j,?_,?_⟩
    · rw [part_sub,part_copies,t,rest.eq_2 (i:=k+1),dif_pos (Nat.succ_lt_succ e)]
      rfl
    · rw [map_sub,Pi.sub_apply,r,coord_basis_nat]
      by_cases z : i=j
      · subst i; simp [j]
      rw [if_neg z]
      have f : i.val≠k := fun a => z (Fin.ext a)
      rw [sub_zero]
      by_cases t' : i.val < k
      · rw [if_pos t',if_pos (show i.val < k+1 by omega)]
      · rw [if_neg t',if_neg (show ¬i.val < k+1 by omega)]

theorem approximation_mod (a : Part y) (i : Fin N) :
    (approximation a i:ℤ) ≡ coord y a i [ZMOD (N+1).factorial] := by
  obtain ⟨b,t,r⟩ := part_tail a i le_rfl
  rw [if_pos i.isLt] at r
  have h : High (N+1) b.val := t.symm ▸ (rest_invariant a.ok le_rfl).1
  obtain ⟨c,p⟩ := part_power b h
  apply Int.modEq_iff_dvd.mpr
  rw [← r,p,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  exact dvd_mul_right _ _

end WilliamsSSE.Paper.Fast
end
