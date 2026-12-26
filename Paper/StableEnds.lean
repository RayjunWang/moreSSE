import Paper.StableChoose

/-! # The two block markers have height one and commute with time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
open Matrix Williams.Components Williams.PositiveDelay WilliamsSSE.Filtered Corner
variable {J K Z : Type} [Fintype J] [LinearOrder J] [Fintype K] [DecidableEq K]
  [PartialOrder Z] [Fintype Z] [DecidableEq Z] {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l : J → Z} {r : K → Z}
  {a : Linear.Frame A l q} {b : Linear.Frame D r q}
  {X : Matrix J K ℤ} {Y : Matrix K J ℤ}
variable [Algebra ℚ E] [FiniteDimensional ℚ E]
  [Algebra ℚ F] [FiniteDimensional ℚ F]
  {e f z : E} {I : Ideal E} {π : E →ₐ[ℚ] F}
  {d s s₀ n₀ α β γ η θ c t₁ t₂ : ℕ}
  {o : Basis (Fin s) ℚ E} {o' : Basis (Fin s₀) ℚ F}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ}
variable {ι : E →ₐ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ}
  {i : blocks A D l r →+* E}
open WilliamsSSE.Linear (Height)

omit [DecidableEq Z] [Fintype Z] in
theorem left_end (A : Matrix J J ℕ) (D : Matrix K K ℕ) (l : J → Z) (r : K → Z) :
    let U := Filtered.fst A D l r
    U*U=U ∧ Height U.val 1 := by
  intro U
  refine ⟨Subtype.ext ?_,block_bound Linear.identity (fun _ _ => by simp)⟩
  simp [U,Filtered.fst,fromBlocks_multiply]

omit [DecidableEq Z] [Fintype Z] in
theorem right_end (A : Matrix J J ℕ) (D : Matrix K K ℕ) (l : J → Z) (r : K → Z) :
    let U := Filtered.snd A D l r
    U*U=U ∧ Height U.val 1 := by
  intro U
  refine ⟨Subtype.ext ?_,block_bound (fun _ _ => by simp) Linear.identity⟩
  simp [U,Filtered.snd,fromBlocks_multiply]

omit [DecidableEq Z] [Fintype Z] in
theorem tick_center (a : Linear.Frame A l q) (b : Linear.Frame D r q)
    (U : blocks A D l r) : Commute (port a b) U := by
  apply Subtype.ext
  exact (show Commute (diagPair A D) U.val from (member_iff.mp U.property).1).pow_left q

omit [DecidableEq Z] [Fintype Z] in
theorem tick_pos (a : Linear.Frame A l q) (b : Linear.Frame D r q) :
    Good (port a b).val := by
  change Good ((diagPair A D)^q)
  rw [← combined_int]
  exact (good_ints _).pow _

end WilliamsSSE.Paper.StableOrder
end
