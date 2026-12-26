import Paper.ScanCongruence
import Paper.ResidueCommon

/-! # An upper shift with a free last row -/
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

def companion (n : ℕ) (w : ℕ → ℤ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i j => if i.val=n then w j.val else if j.val=i.val+1 then 1 else 0

def scan (N : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i : Fin (n+1)) := start N A 1 i

theorem start_entry (N : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i u j : Fin (n+1)) :
    (scan N A i).a u j = (if u=j then 1 else 0) - tau N *
      (if u < i then (A u j : RingAt N) else 0) := by
  rw [scan,start]
  dsimp
  congr 2
  rw [sum_eq_single u]
  · simp
  · intro v _ vne
    simp [Ne.symm vne]
  simp

theorem start_off (e : j.val ≠ u.val+1) (f : u ≠ j) :
    (scan N (companion n w) i).a u j=0 := by
  rw [start_entry,if_neg f]
  split
  · next v =>
      have z : u.val ≠ n := by have := Fin.lt_def.mp v;omega
      simp [companion,z,e]
  simp

theorem start_diag : (scan N (companion n w) i).a u u=1 := by
  rw [start_entry,if_pos rfl]
  split
  · next v =>
      have z : u.val ≠ n := by have := Fin.lt_def.mp v;omega
      simp [companion,z]
  simp

theorem start_above (g : j.val=u.val+1) (e : u < i) :
    (scan N (companion n w) i).a u j = -tau N := by
  have z : u.val ≠ n := by omega
  have ne : u ≠ j := fun a => by rw [a] at g;omega
  simp [start_entry,ne,e,companion,z,g]

theorem start_col (N : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i u : Fin (n+1)) :
    (scan N A i).b u = if u=i then -tau N else 0 := by
  by_cases e : u=i <;> simp [scan,start,Matrix.one_apply,e]

end WilliamsSSE.Paper.Scan
end
