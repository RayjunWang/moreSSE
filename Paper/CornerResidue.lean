import Paper.CornerWhole
import Paper.Doubling

/-! # Residues of the multiplication table modulo a denominator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {m : ℤ} {q : ℕ}

def entry (o : Basis (Fin s) ℚ E) (x : E) (i : Fin s) := ⌊o.repr x i⌋

theorem entry_eq (u : Forms.Integral Λ.toAddSubgroup o) (p : x ∈ Λ) (i : Fin s) :
    (entry o x i:ℚ) = o.repr x i := by
  obtain ⟨a,e⟩ := u.2 x p i
  rw [entry,e,Int.floor_intCast]

theorem entry_mul (u : Forms.Integral Λ.toAddSubgroup o) (p : z ∈ Λ) (h : x ∈ Λ) (i : Fin s) :
    entry o (z*x) i = ∑ j, entry o x j * entry o (z*o j) i := by
  apply Int.cast_injective (α:=ℚ)
  rw [entry_eq u (Λ.mul_mem p h),Int.cast_sum]
  calc
    _ = o.coord i (z * ∑ j, o.repr x j • o j) := by rw [o.sum_repr];rfl
    _ = _ := by
      simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Int.cast_mul,entry_eq u h,entry_eq u (Λ.mul_mem p (u.1 j))]
      rfl

def residue (q : ℕ) (o : Basis (Fin s) ℚ E) (x : E) : Fin s → ZMod q :=
  fun i => (entry o x i:ZMod q)

def actionMod (q : ℕ) (o : Basis (Fin s) ℚ E) (z : E) :
    (Fin s → ZMod q) →+ (Fin s → ZMod q) where
  toFun x i := ∑ j, x j * residue q o (z*o j) i
  map_zero' := by funext; simp
  map_add' x y := by funext; simp [add_mul,Finset.sum_add_distrib]

theorem mod_step (u : Forms.Integral Λ.toAddSubgroup o) (p : z ∈ Λ) (h : x ∈ Λ) (q : ℕ) :
    actionMod q o z (residue q o x) = residue q o (z*x) := by
  funext i
  change (∑ j, (entry o x j:ZMod q) * entry o (z*o j) i) = (entry o (z*x) i:ZMod q)
  rw [entry_mul u p h]
  simp

theorem mod_iter (u : Forms.Integral Λ.toAddSubgroup o) (p : z ∈ Λ) (h : x ∈ Λ)
    (q k : ℕ) :
    (actionMod q o z)^[k] (residue q o x) = residue q o (z^k*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,mod_step u p (Λ.mul_mem (Λ.pow_mem p _) h),
      pow_succ',mul_assoc]

end WilliamsSSE.Paper.Corner
end
