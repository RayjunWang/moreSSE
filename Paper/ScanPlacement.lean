import Paper.ScanZero

/-! # A leading identity rectangle costs zero at all levels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Scan
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Paper.Residues
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r l : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}
variable {F : Board l N} {U : RingAt N}

structure Fixed (i : Fin l) (F : Board l N) (k : ℕ) : Prop where
  block (r j : Fin l) : k ≤ r.val → k ≤ j.val → i ≤ j →
    F.a r j=if r=j then 1 else 0
  row (j : Fin l) : k ≤ j.val → F.c j=if i=j then -1 else 0
  before : k ≤ i.val → F.e=1

theorem fixed_start (i : Fin l) (C : Matrix (Fin l) (Fin l) ℤ) (N : ℕ) :
    Fixed i (start N 1 C i) 0 := by
  constructor
  · intro r j _ _ g
    have z (u : Fin l) :
        (if u < i then (C r u:RingAt N)*(↑((1:Matrix (Fin l) (Fin l) ℤ) u j)) else 0)=0 := by
      split
      · rename_i p
        rw [Matrix.one_apply_ne (p.trans_le g).ne,Int.cast_zero,mul_zero]
      rfl
    simp only [start,z,sum_const_zero,mul_zero,sub_zero]
  · intro j _
    by_cases w : i=j <;> simp [start,Matrix.one_apply,w]
  intro _
  rfl

theorem Fixed.next {i : Fin l} (t : Fixed i F k) (v : k < l) :
    Fixed i (step F ⟨k,v⟩) (k+1) := by
  let u : Fin l := ⟨k,v⟩
  change Fixed i (step F u) (k+1)
  have z (j : Fin l) (a : k+1 ≤ j.val) (w : i ≤ j) : F.a u j=0 := by
    have d : u ≠ j := fun e => by subst j;dsimp [u] at a;omega
    rw [t.block u j le_rfl (by omega) w,if_neg d]
  constructor
  · intro r j a b w
    simp only [step,z j b w,mul_zero,sub_zero,t.block r j (by omega) (by omega) w]
  · intro j a
    by_cases w : i=u
    · have v : i ≤ j := by rw [w];exact show k ≤ j.val by omega
      simp only [step,z j a v,mul_zero,sub_zero,t.row j (by omega)]
    simp only [step,t.row u le_rfl,if_neg w,zero_mul,sub_zero,t.row j (by omega)]
  intro e
  have w : i ≠ u := fun q => by subst i;dsimp [u] at e;omega
  simp only [step,t.row u le_rfl,if_neg w,zero_mul,sub_zero,t.before (by omega)]

theorem fixed_through {i : Fin l} (w : Fixed i F 0) (a : k ≤ l) :
    Fixed i (through F k) k := by
  induction k with
  | zero => exact w
  | succ k ih =>
    rw [through_succ F (by omega)]
    exact (ih (by omega)).next _

end WilliamsSSE.Paper.Scan
end
