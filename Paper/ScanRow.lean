import Paper.ScanRead

/-! # The last row evolves by Horner's recurrence -/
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
variable {i j u : Fin (n+1)} {w : ℕ → ℤ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

theorem far (v : k < j.val) :
    (state N w i k).c j = -(companion n w i j : RingAt N) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : k < n+1 := by omega
    let u : Fin (n+1) := ⟨k,a⟩
    have z : (state N w i k).a u j = 0 := by
      have b : u.val = k := rfl
      have ne : u ≠ j := fun h => by rw [h] at b;omega
      rw [(tail (u:=u) (j:=j) le_rfl (by omega)).1,start_off (by omega) ne]
    rw [update a]
    change _ - _ * (state N w i k).a u j = _
    rw [z,mul_zero,sub_zero,ih (by omega)]

theorem next_row (h : 0 < N) (f : j.val=u.val+1) (e : u < i) :
    (state N w i j.val).c j =
      -(companion n w i j : RingAt N) + (state N w i u.val).c u * tau N := by
  rw [f,update u.isLt]
  change (state N w i u.val).c j -
    (state N w i u.val).c u * recip ((state N w i u.val).a u u) *
      (state N w i u.val).a u j = _
  rw [far (by omega),state_diag le_rfl,recip_one h,mul_one,
    (tail (u:=u) (j:=j) le_rfl (by omega)).1,start_above f e]
  ring

theorem early (h : 0 < N) (e : i.val < n) {j : Fin (n+1)} (v : j.val ≤ i.val) :
    (state N w i j.val).c j = 0 := by
  have a : companion n w i j = 0 := by simp [companion,e.ne,show j.val ≠ i.val+1 by omega]
  by_cases z : j.val=0
  · rw [z]
    change -(companion n w i j : RingAt N)=0
    simp [a]
  let u : Fin (n+1) := ⟨j.val-1,by omega⟩
  have f : j.val=u.val+1 := by dsimp [u];omega
  have m : u.val < i.val := by omega
  rw [next_row h f (Fin.lt_def.mpr m),a,early h e (j:=u) m.le]
  simp
termination_by j.val
decreasing_by omega

def roll (N : ℕ) (w : ℕ → ℤ) : ℕ → RingAt N
  | 0 => (w 0 : RingAt N)
  | j+1 => w (j+1) + roll N w j * tau N

theorem final_row (h : 0 < N) (j : Fin (n+1)) :
    (state N w (Fin.last n) j.val).c j = -roll N w j.val := by
  have a : companion n w (Fin.last n) j = w j.val := by simp [companion]
  by_cases z : j.val=0
  · rw [z]
    change -(companion n w (Fin.last n) j : RingAt N) = -((w 0:ℤ):RingAt N)
    rw [a,z]
  let u : Fin (n+1) := ⟨j.val-1,by omega⟩
  have f : j.val=u.val+1 := by dsimp [u];omega
  have v : u < Fin.last n := Fin.lt_def.mpr (show u.val < n by omega)
  rw [next_row h f v,a,final_row h u,f,roll]
  ring
termination_by j.val
decreasing_by omega

end WilliamsSSE.Paper.Scan
end
