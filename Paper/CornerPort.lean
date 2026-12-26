import Paper.CornerInteger
import Paper.CornerShiftPair

/-! # Reading source automorphisms from the same two-object order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
open Matrix Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K P₀ : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [PartialOrder P₀]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l₁ : J → P₀} {l₂ : K → P₀}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ} {η θ q c : ℕ}
variable {a : Linear.Frame A l₁ q} {b : Linear.Frame D l₂ q}
  {X Y : blocks A D l₁ l₂}

abbrev port (a : Linear.Frame A l₁ q) (b : Linear.Frame D l₂ q) :=
  Filtered.time (block_time a b)

theorem source_shape (p : Arrow (Filtered.fst A D l₁ l₂) (Filtered.fst A D l₁ l₂) X) :
    X.val = fromBlocks X.val.toBlocks₁₁ 0 0 0 := by
  let u := Filtered.fst A D l₁ l₂
  have w : u.val*X.val*u.val=X.val :=
    congrArg Subtype.val (show u*X*u=X by rw [show u*X=X from p.src,show X*u=X from p.dst])
  conv_lhs at w => lhs;rhs;rw [← fromBlocks_toBlocks X.val]
  simpa [u,Filtered.fst,fromBlocks_multiply] using w.symm

theorem source_pair
    (p : Cross (port a b) (Filtered.fst A D l₁ l₂) (Filtered.fst A D l₁ l₂) X Y n) :
    Linear.Pair A A l₁ l₁ q X.val.toBlocks₁₁ Y.val.toBlocks₁₁ n := by
  obtain ⟨u,v⟩ := member_iff.mp X.property
  obtain ⟨w,z⟩ := member_iff.mp Y.property
  have h := congrArg Subtype.val p.first
  have g := congrArg Subtype.val p.last
  rw [source_shape p.a] at u v
  rw [source_shape p.b] at w z
  simp only [Subring.coe_mul,Subring.coe_pow] at h g
  rw [source_shape p.a,source_shape p.b] at h g
  refine ⟨⟨?_,?_,?_,?_⟩,(allowed.mp v).1,(allowed.mp z).1⟩
  · simpa [diagPair,fromBlocks_multiply] using u
  · simpa [diagPair,fromBlocks_multiply] using w
  · simpa [diagPair,port,Filtered.time,Filtered.fst,fromBlocks_multiply,
      fromBlocks_diagonal_pow,pow_mul] using h
  simpa [diagPair,port,Filtered.time,Filtered.fst,fromBlocks_multiply,
    fromBlocks_diagonal_pow,pow_mul] using g

theorem source_later (a : Linear.Frame A l₁ q) (b : Linear.Frame D l₂ q)
    (X : blocks A D l₁ l₂) (j : ℕ) :
    (port a b^j*X).val.toBlocks₁₁=ints A^(q*j)*X.val.toBlocks₁₁ ∧
    (port a b^j*X).val.toBlocks₁₂=ints A^(q*j)*X.val.toBlocks₁₂ := by
  rw [Subring.coe_mul,Subring.coe_pow]
  have eq : ∀ M : Matrix (J ⊕ K) (J ⊕ K) ℤ,
      ((port a b).val^j*M).toBlocks₁₁=ints A^(q*j)*M.toBlocks₁₁ ∧
      ((port a b).val^j*M).toBlocks₁₂=ints A^(q*j)*M.toBlocks₁₂ := by
    intro M
    rw [← fromBlocks_toBlocks M]
    simp [port,Filtered.time,diagPair,fromBlocks_diagonal_pow,fromBlocks_multiply,pow_mul]
  exact eq _

end WilliamsSSE.Paper.Corner
end
