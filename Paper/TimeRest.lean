import Paper.TimePeel

/-! # Successive modular clearing and a finite expansion of each symbol -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {N q k : ℕ} {h : 0 < N} {x y z : RingAt N}

def rest (h : 0 < N) (x y : RingAt N) : ℕ → RingAt N
  | 0 => x
  | i+1 => if e : i<N then peel h (rest h x y i) y ⟨i,e⟩ else 0

theorem rest_invariant (g : Permitted h x y) (e : k ≤ N) :
    High k (rest h x y k) ∧ Permitted h (rest h x y k) y := by
  induction k with
  | zero => exact ⟨High.zero _,g⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    rw [rest,dif_pos (show k<N from e)]
    exact ⟨(u.chunk_sub (i:=⟨k,e⟩) v).mul _,(peel_digit v _).1⟩

def weightAt (h : 0 < N) (x y : RingAt N) (i : Fin N) :=
  residue h (rest h x y i.val) i

theorem expand_digit (g : Permitted h x y) :
    digit h x y = ∑ i : Fin N, weightAt h x y i • digit h (tau N^i.val) y := by
  let f (k : ℕ) := digit h (rest h x y k) y
  have e : f N = 0 := by
    obtain ⟨p,r⟩ := rest_invariant g (le_refl N)
    exact p.digit r
  calc
    _ = f 0 - f N := by rw [e,sub_zero];rfl
    _ = ∑ i : Fin N, (f i.val - f (i.val+1)) := by
      rw [← sum_range_sub' f,← Fin.sum_univ_eq_sum_range]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have u := (rest_invariant g i.isLt.le).2
      unfold f
      rw [rest.eq_2,dif_pos i.isLt]
      exact (peel_digit u i).2

end WilliamsSSE.Paper.Fast
end
