import Paper.SmallLag

/-! # Recurrence and transfer of primitivity across the incidence -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}

theorem climb (i j : Fin (m+1)) (r : Slot) (h : j.val = i.val+1) :
    compact m S (i,r) (j,r) = 1 := by
  have e : j ≠ 0 := by intro z; rw [z,Fin.val_zero] at h; omega
  simp [compact,Factorial.block,e,h]

theorem walk (i : Fin (m+1)) (r : Slot) (n : ℕ) (l : i.val+n < m+1) :
    (compact m S ^ n) (i,r) (⟨i.val+n,l⟩,r) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply through (ih (by omega))
    exact (climb (S:=S) _ _ _ rfl).trans_ne one_ne_zero

theorem recur (hn : ∀ b, 0 < S m b b) : Recurrent (compact m S) := by
  rintro ⟨i,b⟩
  let l : Fin (m+1) := Fin.last _
  have e : (compact m S ^ (m-i.val)) (i,b) (l,b) ≠ 0 := by
    have z := walk (S:=S) i b (m-i.val) (by omega)
    have t : (⟨i.val+(m-i.val),by omega⟩ : Fin (m+1)) = l := Fin.ext (by
      change i.val+(m-i.val) = m
      omega)
    rwa [t] at z
  have g : compact m S (l,b) (0,b) ≠ 0 := by
    rw [compact_home]
    exact (hn b).ne'
  have q : (compact m S ^ i.val) (0,b) (i,b) ≠ 0 := by simpa using walk (S:=S) 0 b i.val (by simp only [Fin.val_zero,zero_add];exact i.isLt)
  refine ⟨m-i.val+1+i.val,by omega,?_⟩
  rw [pow_add,pow_succ]
  exact through (through e g) q


theorem reverse_recur (hn : ∀ b, 0 < S m b b) : Recurrent (front m S) := by
  intro i
  obtain ⟨n,h,t⟩ := recur (S:=fun n => (S n)ᵀ) hn i
  refine ⟨n,h,?_⟩
  rw [front,← transpose_pow,transpose_apply]
  exact t

theorem primitive_reverse {A : Matrix I I ℕ} (p : PrimitiveGraph A) : PrimitiveGraph Aᵀ := by
  obtain ⟨h,n,q,b⟩ := p
  exact ⟨h,n,q,fun i j => by rw [← transpose_pow,transpose_apply]; exact b j i⟩

theorem primitive (l : ∀ n : Fin (m+1), ∀ i, ∑ j, S n.val i j = p (n.val+1))
    (q : repeatBlock m drop * ints (front m S ^ (2*(m+1))) = 0)
    (hn : ∀ b, 0 < S m b b) (t : PrimitiveGraph (Renewal.graph m p)) :
    PrimitiveGraph (front m S) :=
  (shift l q).flip.primitive (reverse_recur hn) (primitive_reverse t)

end WilliamsSSE.Paper.SmallGraphs
end

