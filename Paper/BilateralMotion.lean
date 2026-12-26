import Paper.BilateralPivot
import Paper.Decoration

/-!
# One block code realizes all the period tables of a decorated word
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Paper.Decoration
variable {m n r d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {U : Mat m n} {u : Moves A B} {v : Moves B C}

/-- The same code works at every period, with the given label choices. -/
def ActsOnCycles (F : Code (edgeGraph A) (edgeGraph B)) (u : Moves A B) :=
  ∀ (d : ℕ) [NeZero d] (x : Point d A), F.e (periodicPath x) =
    periodicPath ((u d).functor x)

theorem ActsOnCycles.compose {F : Code (edgeGraph A) (edgeGraph B)}
    {G : Code (edgeGraph B) (edgeGraph C)} (h : ActsOnCycles F u) (k : ActsOnCycles G v) :
    ActsOnCycles (F.comp G) (thenMove u v) := by
  intro d hd x
  change G.e (F.e (periodicPath x)) = _
  rw [h,k,then_apply]

theorem ActsOnCycles.inverse {F : Code (edgeGraph A) (edgeGraph B)}
    (h : ActsOnCycles F u) : ActsOnCycles F.inv (Decoration.inverse u) := by
  intro d hd y
  apply F.e.injective
  change F.e (F.e.symm _) = _
  rw [Equiv.apply_symm_apply,h,inverse_apply,Equiv.apply_symm_apply]

theorem raw_action (w : Raw A B U u) :
    ∃ (F : Code (edgeGraph A) (edgeGraph B)) (n : ℕ),
      F.Reads 0 n ∧ F.inv.Reads n 0 ∧ ActsOnCycles F u := by
  induction w with
  | step p q => exact ⟨pivotCode p q,1,pivot_local p q,unpivot_local p q,
      fun _ _ x => pivot_periodic p q x⟩
  | join _ _ hp hq =>
    obtain ⟨F,k,h,r,f⟩ := hp
    obtain ⟨G,l,g,s,t⟩ := hq
    exact ⟨F.comp G,k+l,h.compose g,by rw [Nat.add_comm k l]; exact s.compose r,f.compose t⟩

end WilliamsSSE.Paper.Conjugacy
end
