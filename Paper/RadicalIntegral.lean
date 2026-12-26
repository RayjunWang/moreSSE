import Paper.RadicalReduce

/-! # Working with genuine order units and their reductions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Radical
open Module
variable {R : Type} [Ring R] [Algebra ℚ R] {J : Ideal R}
  {x y : R} {c : Dual ℚ R} {a b : ℚ} {u : Rˣ} {n h : ℕ}
variable {A : Fin n → R} {f : Fin n → Dual ℚ R} {i j : Fin n}
  {U G : Type} [Group U] [Group G] [Finite G]

def embed (Λ : Subring R) : Λˣ →* Rˣ := Units.map Λ.subtype.toMonoidHom

omit [Algebra ℚ R] in
theorem lift {Λ : Subring R} (l : x ∈ Λ) (b : x^h=0) :
    ∃ u : Λˣ, (embed Λ u:R)=1+x := by
  let y : Λ := ⟨x,l⟩
  have p : IsNilpotent y :=
    ⟨h,Subtype.ext (by rw [Subring.coe_pow];exact b)⟩
  obtain ⟨u,c⟩ := p.isUnit_one_add
  refine ⟨u,?_⟩
  change ((u.val : Λ):R) = _
  rw [c]
  rfl

theorem integral (t : Triangular J A f) (p : Principal J x)
    (b : ∀ y ∈ J, y^h=0) (Λ : Subring R) (a : ∀ i, A i ∈ Λ) (φ : Λˣ →* G) :
    ∃ v : Λˣ, φ v=1 ∧ Principal J ((embed Λ v:R)*x) ∧
      ∀ i, |f i ((embed Λ v:R)*x-1)| ≤ (Nat.card G:ℚ) :=
  reduction t p (embed Λ) φ fun i => lift (a i) (b _ (t.inJ i))

end WilliamsSSE.Paper.Radical
end
