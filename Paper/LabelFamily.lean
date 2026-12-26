import Paper.LabelDomain

/-! # Exact output specifications for the canonical residue lists -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}
open Williams.Layer Symbols
open scoped Fin.CommRing
variable {N : ℕ} {v : ∀ x, SG.Vector (n x)}
open Machine.Binary
open ShortLag (digits)

namespace Label
open Williams.Components

theorem rebuild (z : Label) : fromVector z.large (-z.symbol) = z := by
  have e := z.read
  obtain ⟨m,h,d,b⟩ := z
  simp only [fromVector]
  congr 1

theorem specification (z : Label) :
    z.matrix.1 = 18*z.m ∧ PrimitiveGraph z.matrix.2 ∧
      Lag z.matrix.2 (source z.m).2 (forward z.m) (Factorial.reverse (-z.symbol)) (lag z.m) := by
  have p : 0 < z.m := (Nat.zero_lt_two.trans_le z.large)
  exact ⟨dimension _ p,named_primitive _ p,numbered_lag _ p⟩

theorem unique {m : ℕ} (h : 2 ≤ m) (Y : Square) (e : ShiftEquivalent (source m) Y) :
    ∃! z : Label, z.m = m ∧ WilliamsSSE.SSE z.matrix Y := by
  obtain ⟨a,w,k⟩ := exhaustive (by omega) Y e
  refine ⟨fromVector h a,⟨rfl,by rw [from_matrix];exact w⟩,?_⟩
  rintro z ⟨rfl,u⟩
  have f : -z.symbol = a := k _ u
  rw [← f]
  exact z.rebuild.symm

end Label

end WilliamsSSE.Paper.Fast.Materialize
end
