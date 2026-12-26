import Paper.ShortPivot

/-!
# Marked elementary moves and their induced point maps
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

def Motion (A : Mat m m) (B : Mat n n) (a : Fin m → M) (b : Fin n → M)
    (u : Moves A B) : Prop :=
  ∃ P, Decoration.Raw A B P u ∧ Marks.cols a (cm (ints P)) = b

theorem Motion.join {C : Mat l l} {c : Fin l → M} {u : Moves A B} {v : Moves B C}
    (s : Motion A B a b u) (t : Motion B C b c v) :
    Motion A C a c (thenMove u v) := by
  obtain ⟨P,p,rfl⟩ := s
  obtain ⟨Q,q,rfl⟩ := t
  exact ⟨_,p.join q,by rw [ints_mul,cm_mul,cols_mul]⟩

theorem Motion.follows {u : Moves A B} (s : Motion A B a b u) :
    Transport.Follows A B a b u := by
  obtain ⟨P,p,rfl⟩ := s
  exact ⟨0,P,p.delayed,by rw [pow_zero,one_smul]⟩

theorem mark_gate {live : Fin m → Prop}
    (w : ∀ i, live i → b (g i) = a i) (z : ∀ i, ¬ live i → a i = 0) :
    Marks.cols b (cm (ints (gate g live))) = a := by
  classical
  funext i
  by_cases h : live i
  · simp [Marks.cols, Marks.ev,cm,ints,gate,h,w i h,Matrix.col]
  · simp [Marks.cols, Marks.ev,cm,ints,gate,h,z i h,Matrix.col]

end WilliamsSSE.Paper.ShortEdges
end
