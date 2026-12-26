import Paper.CornerBasis

/-! # Explicit bit budgets for the projection data -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {a : Gauge (part e)} {r H N : ℕ}

variable {u v a₀ b₀ : ℕ}

def roomBits (s n u v : ℕ) :=
  let t := Forms.workBits s u
  1+v+1+t+1+(n+(t+v))+1

theorem room_size (s n : ℕ) (t : Forms.Fits r u) (w : Forms.Fits H v) :
    Forms.Fits (room s n r H) (roomBits s n u v) := by
  have m := Forms.oneBit.add ((Forms.count s).mul t)
  exact ((Forms.twoBit.add w).add m).add ((Forms.count n).mul (m.mul w))

def graphBits (s n u v a₀ : ℕ) :=
  Local.totalBits s n a₀ (Forms.capBits n (roomBits s n u v)) u

theorem size (s n : ℕ) (t : Forms.Fits r u) (w : Forms.Fits H v) (q : Forms.Fits d a₀) :
    Forms.Fits (Local.total n (Forms.limit s n r) d (Forms.cap n (room s n r H)))
      (graphBits s n u v a₀) :=
  Local.total_size s n t q (Forms.cap_bits n (room_size s n t w))

theorem dim (o : Basis (Fin s) ℚ E) (e : E) : finrank ℚ (part e) ≤ s := by
  let _ : FiniteDimensional ℚ E := Module.Finite.of_basis o
  exact dimension o e

end WilliamsSSE.Paper.Corner
end
