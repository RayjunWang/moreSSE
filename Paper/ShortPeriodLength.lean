import Paper.ShortRead

/-!
# Every private edge on a periodic point is short
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Rounding.Hub Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

namespace PrivateGraph

variable {m' : ℕ} {Q : Matrix (Fin n) (Fin n) Z}
  {e : Fin m ≃ Vertex H P} {f : Fin m' ≃ Vertex H Q}

variable [NeZero d]

def length : Vertex H P → ℕ
  | .inl _ => 0
  | .inr v => v.1.1.2.val + 1

theorem prev_length (v : Interior H P) : length (prev v) ≤ length (.inr v) := by
  unfold prev
  split
  · exact Nat.zero_le _
  · exact le_rfl

theorem elapsed (x : Point d (graph e)) (i : Fin d) : pos (node x i) < d := by
  have s (j : Fin d) (k : -(pos (node x (j+1)) : ℤ) < 0) :
      -(pos (node x j) : ℤ) = -(pos (node x (j+1)) : ℤ) + 1 := by
    rcases h : node x (j+1) with l|v
    · rw [h] at k
      simp [pos] at k
    rw [← h,progresses x j v h]
    omega
  have := Transport.periodic_height (fun j => -(pos (node x j) : ℤ)) s i
  omega

theorem short (x : Point d (graph e)) (i : Fin d) : length (node x i) ≤ d := by
  have aux (p : ℕ) (j : Fin d) (s : H < pos (node x j)+p) : length (node x j) ≤ d := by
    induction p generalizing j with
    | zero =>
      have := bounded (node x j)
      omega
    | succ p ih =>
      have h := legal x j
      rcases k : node x (j+1) with l|v
      · rw [k] at h
        have no := elapsed x j
        rcases f : node x j with a|z
        · exact Nat.zero_le _
        rw [f] at h no
        rw [length,← ((finish _ _ _).mp h).1]
        exact no
      · have y := progresses x j v k
        have z := ih (j+1) (by omega)
        rw [k] at h z
        rw [((into _ _ _).mp h).1]
        exact le_trans (prev_length v) z
  exact aux (H+1) i (by omega)

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
