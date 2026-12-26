import Paper.ShortSources

/-!
# Acyclic sources leave every periodic signal unchanged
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
variable {h : Fin n → ℕ} {s : ℕ}

def SamePoints (b : Fin n → M) (A B : Mat n n) : Prop :=
  ∃ u : Moves A B, Motion A B b b u ∧
    ∀ (d : ℕ) [NeZero d] (x : Point d A), ((u d).functor x).val = x.val

theorem SamePoints.refl (b : Fin n → M) (B : Mat n n) : SamePoints b B B := by
  refine ⟨stay B,⟨_,Decoration.Raw.zero B,?_⟩,fun _ _ _ => rfl⟩
  rw [← pow_zero B,ints_pow,cm_pow,pow_zero,cols_id]

theorem SamePoints.next (q : Lower B h) (v : Vanish b h)
    (w : SamePoints b (cut B h 0) (cut B h s)) :
    SamePoints b (cut B h 0) (cut B h (s+1)) := by
  obtain ⟨u,p,e⟩ := w
  obtain ⟨z,r,k⟩ := recorded (cut_rows B h s) (q.copies s) (b := b) (a := b)
    (fun _ _ => rfl) (fun i y => v i (by omega))
  refine ⟨_,p.join r,?_⟩
  intro d _ x
  let y := (u d).functor x
  have g : ((z d).functor y).val = y.val :=
    funext fun i => Prod.ext (k d y i).1 (k d y i).2
  exact g.trans (e d x)

theorem Lower.restore (q : Lower B h) (v : Vanish b h) : SamePoints b (cut B h 0) B := by
  have all (s : ℕ) : SamePoints b (cut B h 0) (cut B h s) := by
    induction s with
    | zero => exact .refl _ _
    | succ _ ih => exact ih.next q v
  have z : cut B h (Finset.univ.sup h) = B := by
    ext i j
    exact if_pos (Finset.le_sup (f := h) (Finset.mem_univ i))
  have t := all (Finset.univ.sup h)
  rwa [z] at t

end WilliamsSSE.Paper.ShortEdges
end
