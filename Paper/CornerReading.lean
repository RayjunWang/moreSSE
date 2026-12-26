import Paper.CornerPort

/-! # Independence of the clearing power for source action and realizability -/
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
variable {M N : Linear.endos A l₁ q}

theorem Reads.compare (u : Reads ψ (port a b) j x X) (v : Reads ψ (port a b) n x Y) :
    ints A^(q*n)*X.val.toBlocks₁₁=ints A^(q*j)*Y.val.toBlocks₁₁ ∧
    ints A^(q*n)*X.val.toBlocks₁₂=ints A^(q*j)*Y.val.toBlocks₁₂ := by
  have g := v.later j
  rw [Nat.add_comm] at g
  have e := (u.later n).unique g
  rw [← (source_later a b X n).1,← (source_later a b X n).2,e]
  exact source_later a b Y j

theorem Reads.lift_iff (u : Reads ψ (port a b) j x X) (v : Reads ψ (port a b) n x Y) :
    Linear.Lifts A D X.val.toBlocks₁₂ ↔ Linear.Lifts A D Y.val.toBlocks₁₂ := by
  rw [← Linear.postpone (q*n), (u.compare v).2,Linear.postpone]

def ActsAs (a : Linear.Frame A l₁ q) (b : Linear.Frame D l₂ q)
    (ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ) (x : E) (M : Linear.endos A l₁ q) :=
  ∃ j X, Reads ψ (port a b) j x X ∧
    X.val=fromBlocks M.val 0 0 0

theorem ActsAs.same (u : ActsAs a b ψ x M) (v : ActsAs a b ψ x N) :
    (Linear.image A D l₁ q M).unop = (Linear.image A D l₁ q N).unop := by
  obtain ⟨i,X,h,g⟩ := u
  obtain ⟨j,Y,k,l⟩ := v
  have w := (h.compare k).1
  simp only [g,l,toBlocks_fromBlocks₁₁] at w
  apply Equiv.ext
  intro z
  obtain ⟨t,rfl⟩ := Linear.onto A D l₁ q z
  change Linear.step M _ = Linear.step N _
  rw [Linear.act,Linear.act]
  apply Subtype.ext
  change Linear.view A D (t.val*M.val) = Linear.view A D (t.val*N.val)
  rw [← Linear.shift_view (q*j),← Matrix.mul_assoc,intertwine (Linear.forward t),Matrix.mul_assoc,w,
    ← Matrix.mul_assoc,← intertwine (Linear.forward t),Matrix.mul_assoc,Linear.shift_view]

def WordLift (a : Linear.Frame A l₁ q) (b : Linear.Frame D l₂ q)
    (ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ) (x : E) :=
  ∃ j X, Reads ψ (port a b) j x X ∧ Linear.Lifts A D X.val.toBlocks₁₂

theorem WordLift.all (p : WordLift a b ψ x) (t : Reads ψ (port a b) n x X) :
    Linear.Lifts A D X.val.toBlocks₁₂ := by
  obtain ⟨j,Y,u,h⟩ := p
  exact (u.lift_iff t).mp h

end WilliamsSSE.Paper.Corner
end
