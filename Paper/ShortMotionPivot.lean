import Paper.ShortMotion

/-!
# An elementary move with explicit action on every periodic signal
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
variable {R : Mat m n} {live : Fin m → Prop} {name : Fin m → Fin n → ℕ → ℕ}

theorem recorded (t : Rows g live R B name) (s : Copies g live A R)
    (w : ∀ i, live i → b (g i) = a i) (z : ∀ i, ¬ live i → a i = 0) :
    ∃ u : Moves B A, Motion B A b a u ∧
      ∀ (d : ℕ) [NeZero d] (x : Point d B) (i : Fin d),
        let y := (u d).functor x
        g (y.val i).1 = (x.val i).1 ∧
        name (y.val i).1 (g (y.val (i+1)).1) (y.val i).2 = (x.val i).2 :=
  ⟨change t.pack s.pack,⟨_,.step t.pack s.pack,mark_gate w z⟩,
    fun _ _ x i => ⟨pivot_site t s x i,pivot_name t s x i⟩⟩

end WilliamsSSE.Paper.ShortEdges
end
