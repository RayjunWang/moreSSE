import Paper.ConeBasis

/-! # Independence from the enumeration used on finite boxes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cone
open Finset
open scoped Classical
variable {I J K : Type} [Fintype I] {n m b c k d : ℕ}
  {x y z : I → ℕ} {w : I → ℤ}


variable {P : (I → ℕ) → Prop}

theorem size_any (h : Fintype.card I ≤ m) [f : Fintype (Piece P c)] :
    Fintype.card (Piece P c) ≤ (c+1)^m := by
  revert f
  let inst : Fintype (Piece P c) := inferInstance
  intro g
  rw [Subsingleton.elim g inst]
  exact size h

theorem Made.decompose (h : Made P c x) [f : Fintype (Piece P c)] :
    ∃ a : Piece P c → ℕ, mix read a = x := by
  revert f
  let inst : Fintype (Piece P c) := inferInstance
  intro g
  rw [Subsingleton.elim g inst]
  exact h

end WilliamsSSE.Paper.Cone
end
