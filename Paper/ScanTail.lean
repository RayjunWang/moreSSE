import Paper.ScanCompanion

/-! # The moving diagonal, column and last entry in the companion scan -/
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

def state (N : ℕ) (w : ℕ → ℤ) (i : Fin (n+1)) (k : ℕ) :=
  through (scan N (companion n w) i) k

theorem update (v : k < n+1) :
    state N w i (k+1) = step (state N w i k) ⟨k,v⟩ := through_succ _ v

theorem tail (e : k ≤ u.val) (f : k ≤ j.val) :
    (state N w i k).a u j = (scan N (companion n w) i).a u j ∧
    (state N w i k).b u = if u=i then -tau N else 0 := by
  induction k generalizing j with
  | zero => exact ⟨rfl,start_col ..⟩
  | succ k ih =>
    have v : k < n+1 := by omega
    rw [update v]
    have g : (state N w i k).a u ⟨k,v⟩ = 0 := by
      have u' : u ≠ ⟨k,v⟩ := fun q => by have := congrArg Fin.val q;dsimp at this;omega
      have t := (show k ≤ u.val by omega)
      have e' := (ih (j:=⟨k,v⟩) t le_rfl).1
      rw [e',start_off (by dsimp;omega) u']
    simpa only [step,g,zero_mul,sub_zero] using ih (j:=j) (by omega) (by omega)

theorem state_diag (f : k ≤ u.val) : (state N w i k).a u u = 1 := by
  rw [(tail f f).1,start_diag]

theorem state_col (f : k ≤ u.val) :
    (state N w i k).b u = if u=i then -tau N else 0 := (tail f f).2

theorem endpt (f : k ≤ i.val) : (state N w i k).e = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have v : k<n+1 := by omega
    have ne : (⟨k,v⟩:Fin (n+1)) ≠ i := fun q => by have := congrArg Fin.val q;dsimp at this;omega
    rw [update v]
    simp [step,state_col (u:=⟨k,v⟩) le_rfl,ne,ih (by omega)]

end WilliamsSSE.Paper.Scan
end
