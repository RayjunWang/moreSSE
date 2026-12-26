import Paper.ShortSignal

/-!
# The two directions of a delay line
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

def up (o : Fin l ≃ Site H (Fin n)) (i : Fin l) := (height (o i)).toNat

def depth (o : Fin l ≃ Site H (Fin n)) (i : Fin l) := (height (o i)).natAbs

def Companion (o : Fin l ≃ Site H (Fin n)) (P : Matrix (Fin n) (Fin n) Z)
    (D : Mat l l) := ints D = (Delay.companion H P).submatrix o o

namespace Companion

theorem next (e : Companion o P D) (i j : Fin l) (p : 0 < D i j)
    (f : height (o j) ≠ 0) : height (o i) = height (o j) + 1 := by
  by_contra k
  have z : (D i j : ℤ) = 0 := by
    change ints D i j = 0
    rw [show ints D = _ from e,submatrix_apply,companion_entry,if_neg f,if_neg k]
    simp
  omega

theorem lower (e : Companion o P D) : Lower D (up o) := by
  intro i j p h
  unfold up at *
  have := e.next i j p (by omega)
  omega

theorem ordered (e : Companion o P D) : Ordered (cut D (up o) 0) (depth o) := by
  intro i j p h
  obtain ⟨y,z⟩ := (cut_lt _ _ _).mp p
  unfold up at y
  unfold depth at *
  have := e.next i j z (by omega)
  omega

end Companion

theorem empty_positive (o : Fin l ≃ Site H (Fin n)) (u : Fin n → M) :
    Vanish (Delay.labels H u ∘ o) (up o) := by
  intro i p
  change 0 < (o i).1.val.toNat at p
  exact if_neg (by omega)

end WilliamsSSE.Paper.ShortEdges
end
