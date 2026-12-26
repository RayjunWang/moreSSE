import Paper.CycleTurn

/-! # The two formulas of Lemma 3.7 in the generator convention of the paper -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial WilliamsSSE.Delay
variable {N m d : ℕ} {M : Type} [AddCommGroup M] [Module Z M]
open scoped Fin.NatCast Fin.CommRing

/-- Here the cycle length is d + 1, so the case d = 0 is included. -/
theorem rotation_charge {g : Fin 2 → M} (p : Model (cycle d) g)
    (N : ℕ) {A : Matrix (Fin m) (Fin m) ℤ} {a : Fin m → M}
    (s : Model (Bridge.turn A) a) :
    price (SG.rule N) A A ((X:Z) • a) a = -generator N (d+1) := by
  have e := Circuit.read N p s 1
  rw [pow_one, Nat.cast_one] at e
  rw [generator, neg_neg]
  exact e

/-- This equality identifies the generator of the one-layer kernel with
the actual signed coordinate, including the sign of the chosen rotation. -/
theorem top_coordinate (h : 0 < N) :
    (Layers.encode (Nat.succ_pos N) (-generator (N+1) (N+1))).val = rot (N+1) N := by
  have e : (1 : Fin (N+1)).val = 1 := by
    change 1 % (N+1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [generator, neg_neg, Layers.encode_rotation, e, pow_one]

variable [NeZero d]

def indices (N d : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun i => 2^(i+1)*d ≤ N)

theorem mem_indices {i : ℕ} : i ∈ indices N d ↔ 2^(i+1)*d ≤ N := by
  rw [indices, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have h₁ : i+1 < 2^(i+1) := Nat.lt_two_pow_self
  have h₂ := Nat.le_mul_of_pos_right (2^(i+1)) (NeZero.pos d)
  omega

/-- Index i in this sum corresponds to l = i + 1 in the paper. -/
theorem cutoff_sum (N d : ℕ) [NeZero d] :
    SG.sign N d = ∑ i ∈ indices N d, (2^i*d) • generator N (2^(i+1)*d) := by
  have p : N < 2^N*d := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_mul_of_pos_right _ (NeZero.pos d))
  rw [series p]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have q : N < 2^(i+1)*d := lt_of_not_ge (fun h => hi (mem_indices.mpr h))
  rw [late q, smul_zero]

theorem exchange_charge {g : Fin d → M} (a : Model (Circuit.system d) g)
    (N : ℕ) {A : Matrix (Fin m) (Fin m) ℤ} {x : Fin m → M × M}
    (t : Model (Bridge.turn A) x) :
    price (SG.rule N) A A (Switch.flip M ∘ x) x =
      ∑ i ∈ indices N d, (2^i*d) • generator N (2^(i+1)*d) :=
  (exchange a N t).trans (cutoff_sum N d)

end WilliamsSSE.Paper.Cycles
end
