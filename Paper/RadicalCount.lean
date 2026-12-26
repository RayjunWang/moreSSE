import Paper.RadicalDelay

/-! # Number of integral test vertices and absolute sizes -/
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

theorem encode (b : Bound f x B) (z : ∀ i, ∃ k : ℤ, f i x = k) :
    ∃ r : Fin n → Fin (2*B+1), ∀ i, f i x = (r i).val-(B:ℚ) := by
  choose k e using z
  have v (i : Fin n) : |k i| ≤ (B:ℤ) := by
    have l := b i
    rw [e] at l
    exact_mod_cast l
  refine ⟨fun i => ⟨(k i+B).toNat,by have := abs_le.mp (v i);omega⟩,fun i => ?_⟩
  rw [e]
  have l : k i = ((k i+B).toNat:ℤ)-B := by have := abs_le.mp (v i);omega
  change (k i:ℚ) = ((k i+B).toNat:ℚ)-B
  exact_mod_cast l

theorem count (t : Chart J A f) (Λ : Subring R) (B T h : ℕ) :
    let S := {u : Λˣ // Vertex J f B T h u}
    Finite S ∧ Nat.card S ≤ (2*B+1)^n := by
  let S := {u : Λˣ // Vertex J f B T h u}
  let y (u : S) : R := (embed Λ u.val:R)-1
  have r (u : S) : ∃ l : Fin n → Fin (2*B+1), ∀ i, f i (y u) = (l i).val-(B:ℚ) :=
    encode u.2.2.1 u.2.2.2.2
  choose c e using r
  have j : Function.Injective c := by
    intro u v w
    have d : y u=y v := by
      have z : (fun i => f i (y u)) = fun i => f i (y v) :=
        funext fun i => by rw [e,w,e]
      exact (t.expand _ u.2.1).symm.trans
        ((congrArg (combine A) z).trans (t.expand _ v.2.1))
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    exact sub_left_inj.mp d
  exact ⟨Finite.of_injective c j,(Nat.card_le_card_of_injective c j).trans
    (by simp [Nat.card_eq_fintype_card])⟩

end WilliamsSSE.Paper.Radical
end
