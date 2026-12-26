import SSE

/-!
# Inversion counts and the parity used by an orbit bijection
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SignGyration
open Finset WilliamsSSE.Orbits WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
variable {N d m n : ℕ}

variable {X Y G : Type} [LinearOrder X] [LinearOrder Y] [Fintype X] [AddCommGroup G]

def inversions (e : X ≃ Y) : ℕ :=
  ∑ x, ∑ y, if x < y ∧ e y < e x then 1 else 0

def parity (e : X ≃ Y) := inversions e % 2

theorem counted (g : G) (e : X ≃ Y) : Orbits.sign g e = inversions e • g := by
  unfold Orbits.sign inversions
  simp only [Finset.sum_smul]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  unfold Orbits.inv
  split <;> simp

theorem twice (g : G) (h : g+g = 0) (n : ℕ) : n • g = (n%2) • g := by
  calc
    _ = (n%2+n/2*2) • g := by rw [Nat.mul_comm (n/2),Nat.mod_add_div]
    _ = _ := by rw [add_smul,mul_smul,two_smul,h,smul_zero,add_zero]

theorem sign_parity (g : G) (h : g+g = 0) (e : X ≃ Y) :
    Orbits.sign g e = parity e • g :=
  (counted g e).trans (twice g h _)

variable {A : Mat m m} {B : Mat n n}

def signAt (w : Plan.Match N A B) (d : ℕ) : ℕ :=
  if r : 0 < d ∧ d ≤ N then parity (w ⟨d-1,by omega⟩).perm else 0

theorem signAt_succ (w : Plan.Match N A B) (i : Fin N) :
    signAt w (i.val+1) = parity (w i).perm := by
  rw [signAt,dif_pos (by omega)]
  rfl

theorem is_bit (w : Plan.Match N A B) (d : ℕ) : signAt w d < 2 := by
  unfold signAt
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

end WilliamsSSE.Paper.SignGyration
end
