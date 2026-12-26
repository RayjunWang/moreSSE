import Paper.ShortLast

/-!
# Uniqueness of the lifted number with a specified target
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Rounding.Hub Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

namespace PrivateGraph

theorem distinct (x y z : Vertex H P) (u b : ℕ)
    (s : u < weight x z) (t : b < weight y z)
    (a : site x = site y) (w : key x z u = key y z b) :
    x = y ∧ u = b := by
  rcases z with j|v
  · rcases x with i|r <;> rcases y with k|q
    · exact ⟨congrArg Sum.inl ((same_site _ _).mp a).2,w⟩
    · have d := ((same_site _ _).mp a).1
      simp [pos] at d
    · have d := ((same_site _ _).mp a).1
      simp [pos] at d
    · obtain ⟨h,e⟩ := determine r q j u b s t a w
      exact ⟨congrArg Sum.inr h,e⟩
  obtain ⟨rfl,rfl⟩ := (into _ _ _).mp s
  obtain ⟨rfl,rfl⟩ := (into _ _ _).mp t
  exact ⟨rfl,rfl⟩

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
