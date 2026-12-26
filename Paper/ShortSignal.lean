import Paper.ShortLift
import Paper.ShortFeeders
import Paper.ShortNoTime

/-!
# A marked comparison with the literal projection on all periodic signals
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

variable {r : Fin n → ℕ} {t : ℕ}

def Cover.signal [NeZero d] (f : Cover A B r t) (x : Point d A) : Signal d n :=
  fun i => (f.loc (x.val i).1, f.key (x.val i).1 (x.val (i+1)).1 (x.val i).2)

theorem Cover.trace (a : Cover A (cut B h 0) r t) (o : Ordered (cut B h 0) r)
    (q : Lower B h) (v : Vanish b h) (s : Timed B b) :
    ∃ w : Moves A B, Transport.Follows A B (b ∘ a.loc) b w ∧
    ∀ (d : ℕ) [NeZero d] (x : Point d A), ((w d).functor x).val = a.signal x := by
  obtain ⟨u,p,k⟩ := a.lift b o
  obtain ⟨z,e,l⟩ := q.restore v
  refine ⟨_,against p e (s.cut_zero v),?_⟩
  intro d _ x
  let y := (u d).functor.symm x
  have h₁ : (u d).functor y = x := Equiv.apply_symm_apply _ x
  have w : a.signal ((u d).functor y) = y.val :=
    funext fun i => Prod.ext (k d y i).1 (k d y i).2
  rw [h₁] at w
  exact (l d y).trans w.symm

end WilliamsSSE.Paper.ShortEdges
end
