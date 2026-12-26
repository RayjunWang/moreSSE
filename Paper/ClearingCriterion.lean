import Paper.ClearingPairs

/-! # Perron criterion for the rational representative with independent clearing times -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}

theorem further (f : Iso A B r s q π ρ X W) (l : Reads B q a X Z) (t : Reads A q b W Y)
    (m n : ℕ) :
    Realized A B Z Y (q*(a+b)) (q*m) (q*n) ↔ Nonnegative A B q X W (a+m) (b+n) := by
  have e : q*m+q*n+q*(a+b) = q*((a+m)+(b+n)) := by ring
  constructor
  · rintro ⟨U,V,hu,hv,w⟩
    rw [e] at w
    refine ⟨U,V,?_,?_,w⟩
    · rw [hu]
      exact l.later f.forward m
    · rw [hv]
      exact t.later f.reverse n
  · rintro ⟨U,V,hu,hv,w⟩
    rw [← e] at w
    exact ⟨U,V,hu.unique (l.later f.forward m),hv.unique (t.later f.reverse n),w⟩

variable [Fintype P] [DecidableEq P]

/-- The signs may be read on any sufficiently late integral model.
The natural rectangles in the conclusion obey the one-step equations. -/
theorem criterion (u : Base A r q π) (v : Base B s q ρ)
    (f : Iso A B r s q π ρ X W) (l : Reads B q a X Z) (t : Reads A q b W Y)
    (h : Cut I J q a b) :
    PhaseSigns r s (ints A^q) (ints B^q) Z ↔
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, Nonnegative A B q X W i j := by
  rw [all_multiples u.labels v.labels (f.equations u v l t h) u.order u.order]
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N+a+b,?_⟩
    intro i hi j hj
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ i)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ j)
    exact (further f l t c d).mp (hN c (by omega) d (by omega))
  · rintro ⟨N,hN⟩
    exact ⟨N,fun i hi j hj =>
      (further f l t i j).mpr (hN _ (by omega) _ (by omega))⟩

theorem invariant (u : Base A r q π) (v : Base B s q ρ)
    (f : Iso A B r s q π ρ X W) (l : Reads B q a X Z) (t : Reads A q b W Y)
    (h : Cut I J q a b) {Z' : Matrix I J ℤ} {Y' : Matrix J I ℤ}
    (l' : Reads B q m X Z') (t' : Reads A q n W Y') (h' : Cut I J q m n) :
    PhaseSigns r s (ints A^q) (ints B^q) Z ↔ PhaseSigns r s (ints A^q) (ints B^q) Z' :=
  (criterion u v f l t h).trans (criterion u v f l' t' h').symm

end WilliamsSSE.Paper.Clearing
end
