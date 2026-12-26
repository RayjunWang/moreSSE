import Paper.ConditionalQuery
import Paper.FirstGame
import Paper.CoreGame

/-! # Finite loss of the block generator before padding -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable (f : Vec n → Vec n)
open Function

theorem telescoping (s : ℕ → ℚ) {m : ℕ} (p : 0 < m) :
    ∃ j : Fin m, |s m-s 0| ≤ m * |s j.val - s (j.val+1)| := by
  have : Nonempty (Fin m) := ⟨⟨0,p⟩⟩
  obtain ⟨j,_,h⟩ := exists_max_image univ
    (fun j : Fin m => |s j.val - s (j.val+1)|) univ_nonempty
  refine ⟨j,?_⟩
  have b (k : ℕ) (hk : k ≤ m) : |s k-s 0| ≤ k * |s j.val-s (j.val+1)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t : |s (k+1)-s k| ≤ |s j.val-s (j.val+1)| := by
        rw [abs_sub_comm]; exact h ⟨k,hk⟩ (mem_univ _)
      have a := gap_triangle t (ih (by omega))
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℚ)*_)]
      exact a
  exact b _ le_rfl

def gap (t : Public f → Bool) :=
  |avg (fun z => accept (t (generate f z))) - avg (fun y => accept (t y))|

structure Focus (k : ℕ) where
  i : Stage n
  j : Ix n
  z : Tape f
  q : Choice n i.val k

def reduced (t : Public f → Bool) (p : Focus f k) :=
  candidate (query f t p.z p.i p.j) p.q

def loss (n k : ℕ) (ε δ : ℚ) :=
  ((n:ℚ)+2)*((trials (n+3):ℚ)*(ε+8*2^k*δ)+slackError (n+3)) + slackError (n+3)

theorem block_security (t : Public f → Bool) {ε : ℚ} (a : 0 < ε) (c : (2:ℚ)*n ≤ 2^k*ε^2) :
    ∃ p : Focus f k, gap f t ≤ loss n k ε (succeeds f (reduced f t p)) := by
  obtain ⟨i,e⟩ := telescoping (fun b => prob f t (atStage f b)) (by omega : 0 < n+2)
  obtain ⟨j,r⟩ := telescoping (fun b => prob f t (atBit f i b))
    (by unfold trials;positivity : 0 < trials (n+3))
  obtain ⟨z,u⟩ := point_bound f t i j
  obtain ⟨q,h⟩ := conditional_bit f (history f z i j) (query f t z i j) a c
  refine ⟨⟨i,j,z,q⟩,?_⟩
  have w := mul_le_mul_of_nonneg_left (u.trans h)
    (by positivity : (0:ℚ) ≤ trials (n+3))
  have b := r.trans w
  rw [show atBit f i 0 = atStage f (i.val+1) from funext (branch_start f i),abs_sub_comm] at b
  have y := gap_triangle b (core_game f t i)
  rw [abs_sub_comm] at y
  have s := e.trans (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _))
  have v := gap_triangle s (head_game f t)
  rw [from_seed,from_uniform,Nat.cast_add,Nat.cast_ofNat] at v
  exact v

end SSEID.Hill
end
