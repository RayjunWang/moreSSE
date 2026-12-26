import Paper.CornerVector

/-! # A single denominator for the entire evaluated element -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {a : Gauge (part e)} {r H N : ℕ}
variable {M R ℓ : ℕ}

theorem scaled (p : Arrow e f x) (q : ℚ) : Arrow e f (q • x) :=
  ⟨by rw [mul_smul_comm,p.src],by rw [smul_mul_assoc,p.dst]⟩

theorem array_smul (b : Basis (Fin n) ℚ (part e)) (c : Basis (Fin n) ℚ (part f))
    (p : Arrow e f x) (q : ℚ) : array b c (scaled p q) = q • array b c p := by
  have h : act (scaled p q) = q • act p :=
    LinearMap.ext fun v => Subtype.ext (mul_smul_comm q v.val x)
  rw [array,h,map_smul,array]

def Den (Λ : Subring E) (o : Basis (Fin s) ℚ E) (ℓ k : ℕ) (x : E) :=
  ∃ m : ℤ, m ≠ 0 ∧ m.natAbs ≤ 2^ℓ ∧ (m:ℚ) • x ∈ Λ ∧ limited o (2^k) ((m:ℚ) • x)

def price (n u v ℓ : ℕ) := n+(n+(Forms.capBits n u+ℓ)+v)

theorem cost_bits {u v : ℕ} (n ℓ : ℕ) (h : Forms.Fits N u) (j : Forms.Fits H v) :
    Forms.Fits (cost n N H (2^ℓ)) (price n u v ℓ) :=
  (Forms.count n).mul (((Forms.count n).mul ((Forms.cap_bits n h).mul
    (show Forms.Fits (2^ℓ) ℓ from le_rfl))).mul j)

theorem measured {u₀ v₀ : ℕ} (u : BasisSize Λ o e b N) (v : BasisSize Λ o f c H)
    (g : Forms.Fits N u₀) (h : Forms.Fits H v₀)
    (p : Arrow e f x) (w : Frames.Low ℓ (array b c p)) :
    Den Λ o ℓ (price n u₀ v₀ ℓ) x := by
  obtain ⟨F,m,nz,l,y,t⟩ := w
  have eq : Forms.rational n F = array b c (scaled p (m:ℚ)) := by rw [array_smul];exact t
  refine ⟨m,nz,y,(integral u.toData v.toData _).mp ⟨F,eq⟩,fun j => ?_⟩
  have low (i j : Fin n) :
      |array b c (scaled p (m:ℚ)) i j| ≤ ((2^ℓ:ℕ):ℚ) := by
    rw [← eq,Forms.rational_apply,← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast l i j
  exact (element u v _ low j).trans (by exact_mod_cast
    (show cost n N H (2^ℓ) ≤ 2^price n u₀ v₀ ℓ from cost_bits n ℓ g h))

end WilliamsSSE.Paper.Corner
end
