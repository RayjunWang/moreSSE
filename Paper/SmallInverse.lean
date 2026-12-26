import Paper.MinorBits

/-! # Polynomial bit size of a scaled integral inner inverse -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Pivot
open Matrix Finset
variable {m n k r t : ℕ}

def inverseBits (m t : ℕ) := m + (m+(m+t)*m)

theorem minor_bound {Y : Z m n} (h : Small t Y) {u : Fin k → Fin m} {v : Fin k → Fin n}
    (z : k ≤ m) :
    Small (inverseBits m t) (embed u v (Y.submatrix u v).adjugate) := by
  have s := adj_size (h.sub u v) z
  have q := (((unit n).sub id v).mul s).mul ((unit m).sub u id)
  exact q.weaken (by
    have d := Nat.mul_le_mul_left (m+t) z
    unfold inverseBits
    omega)

theorem small_inverse {Y : Z m n} (h : Small t Y) :
    ∃ (W : Z n m) (δ : ℤ), δ ≠ 0 ∧ Y*W*Y = δ • Y ∧
      Small (inverseBits m t) W ∧ δ.natAbs ≤ 2^((m+t)*m) := by
  obtain ⟨k,z,⟨u,v,q⟩,ne⟩ := maximum Y
  exact ⟨_,_,q,scaled Y u v q ne,minor_bound h z,
    (det_size (h.sub u v) z).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ z))⟩

end WilliamsSSE.Paper.Pivot
end
