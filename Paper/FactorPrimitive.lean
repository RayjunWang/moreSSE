import Paper.FactorLag

/-! # All return slots are recurrent, hence every representative is primitive -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [Semiring K]
open Williams.Components

theorem climb (i j : Size1 N) (r : Slot) (h : j.val = i.val+1) :
    system a (i,r) (j,r) = 1 := by
  have e : j ≠ 0 := by intro z; rw [z,Fin.val_zero] at h; omega
  simp [system,compact,block,e,h]

theorem walk (i : Size1 N) (r : Slot) (n : ℕ) (l : i.val+n < span N+1) :
    (system a ^ n) (i,r) (⟨i.val+n,l⟩,r) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply through (ih (by omega))
    exact (climb a _ _ _ rfl).trans_ne one_ne_zero

theorem recur (hn : 0 < N) : Recurrent (system a) := by
  rintro ⟨i,b⟩
  let l : Size1 N := Fin.last _
  have e : (system a ^ (span N-i.val)) (i,b) (l,b) ≠ 0 := by
    have z := walk a i b (span N-i.val) (by omega)
    have t : (⟨i.val+(span N-i.val),by omega⟩ : Size1 N) = l := Fin.ext (by
      change i.val+(span N-i.val) = span N
      omega)
    rwa [t] at z
  have g : system a (l,b) (0,b) ≠ 0 := by
    rw [system,compact_home]
    exact (many a hn (show N ≤ span N by unfold span; omega) le_rfl b b).ne'
  have q : (system a ^ i.val) (0,b) (i,b) ≠ 0 := by simpa using walk a 0 b i.val (by simp only [Fin.val_zero,zero_add];exact i.isLt)
  refine ⟨span N-i.val+1+i.val,by omega,?_⟩
  rw [pow_add,pow_succ]
  exact through (through e g) q

theorem primitive (hn : 0 < N) : PrimitiveGraph (system a) :=
  (shift a hn).flip.primitive (recur a hn) (scalar hn).1

end WilliamsSSE.Paper.Factorial
end
