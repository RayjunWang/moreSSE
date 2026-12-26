import Paper.RadicalGrid

/-! # One finite list of tests suffices for the corrected factor in both directions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Radical
open Module
variable {R : Type} [Ring R] [Algebra ℚ R] {J : Ideal R}
  {x y : R} {c : Dual ℚ R} {a b : ℚ} {u : Rˣ} {n h : ℕ}
variable {A : Fin n → R} {f : Fin n → Dual ℚ R} {i j : Fin n}
  {U G : Type} [Group U] [Group G] [Finite G]
variable {B C T : ℕ}
variable {Λ : Subring R}

def Side (n b T h : ℕ) := b+height n b T h+1

theorem Bound.mono (u : Bound f x B) (w : B ≤ C) : Bound f x C :=
  fun i => (u i).trans (by exact_mod_cast w)

theorem finite_test {P : R → Prop} (t : Triangular J A f) (q : Table f A T)
    (b : ∀ y ∈ J, y^h=0) (a : ∀ i, A i ∈ Λ)
    (φ : Λˣ →* G) (p : Principal J (u:R)) (c : Rounding.Between P)
    (v : ∀ z : Λˣ, Vertex J f (Side n (Nat.card G) T h) T h z → P (embed Λ z:R)) :
    ∃ w : Λˣ, φ w=1 ∧
      let g := embed Λ w * u
      Principal J (g:R) ∧ Principal J (↑g⁻¹:R) ∧ P (g:R) ∧ P (↑g⁻¹:R) := by
  obtain ⟨w,k,i,j,m,r⟩ := reduce_pair t q b Λ a φ p
  have l := m.mono (Nat.le_add_right _ (height n (Nat.card G) T h))
  have y := r.mono (Nat.le_add_left _ (Nat.card G))
  exact ⟨w,k,i,j,interpolate t.toChart q b a i l c v,interpolate t.toChart q b a j y c v⟩

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : Matrix I I ℚ} {d : ℕ}

theorem delay (t : Triangular J A f) (q : Table f A T)
    (b : ∀ y ∈ J, y^h=0) (a : ∀ i, A i ∈ Λ)
    (φ : Λˣ →* G) (p : Principal J (u:R)) (F : R →ₗ[ℚ] Matrix I I ℚ)
    (m : ∀ i j, 0 ≤ D i j)
    (v : ∀ z : Λˣ, Vertex J f (Side n (Nat.card G) T h) T h z →
      ∃ k ≤ d, Rounding.Good D k (F (embed Λ z:R))) :
    ∃ w : Λˣ, φ w=1 ∧
      let g := embed Λ w * u
      Principal J (g:R) ∧ Principal J (↑g⁻¹:R) ∧
      Rounding.Good D d (F (g:R)) ∧ Rounding.Good D d (F (↑g⁻¹:R)) := by
  apply finite_test (P:=fun r => Rounding.Good D d (F r)) t q b a φ p
  · intro y z i j r l h
    rw [map_add,map_smul,map_smul]
    exact Rounding.convex D d _ _ i j r l h
  intro z e
  obtain ⟨k,g,r⟩ := v z e
  exact r.mono m g

end WilliamsSSE.Paper.Radical
end
