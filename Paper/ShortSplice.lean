import Paper.ShortClock

/-!
# Composition with the inverse comparison
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay
variable {M : Type} [AddCommGroup M] [Module Z M] {a : Fin m → M} {b : Fin n → M}

theorem against {C : Mat l l} {c : Fin l → M} {u : Moves A B} {v : Moves A C}
    (p : Motion A B a b u) (q : Motion A C a c v) (t : Timed A a) :
    Transport.Follows B C b c (thenMove (Decoration.inverse u) v) := by
  obtain ⟨j,U,j₁,h⟩ := p.back t
  obtain ⟨k,V,k₁,w⟩ := q.follows
  refine ⟨_,_,j₁.join k₁,?_⟩
  rw [Nat.add_comm,pow_add,mul_smul,ints_mul,cm_mul,cols_mul,← cols_scaled,h,w]

end WilliamsSSE.Paper.ShortEdges
end
