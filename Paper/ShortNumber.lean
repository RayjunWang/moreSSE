import Paper.ShortIndex

/-!
# A numbered set of intermediate vertices
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}
variable {f : Fin m → Fin l}

namespace Layer

def number (a : Cover A C r t) (e : Fin n ≃ Index a.loc r t) : Layer a.loc r t n where
  g i := e.symm (send a.loc r t i)
  p j := site (e j)
  through i := by rw [Equiv.apply_symm_apply,site_send]
  first x h := by
    refine ⟨e.symm (.inl ⟨x,h⟩),by simp [site],?_⟩
    intro u y
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact at_base x h _ y
  same j h := by
    obtain ⟨i,z,k⟩ := original a (e j) h
    refine ⟨i,e.symm_apply_eq.mpr z,?_⟩
    exact fun u w => k u (e.symm_apply_eq.mp w)

variable (v : Layer f r t n)

def old (j : Fin n) (h : r (v.p j) ≠ t+1) : Fin m :=
  Classical.choose (v.same j h).exists

theorem restore (j : Fin n) (h : r (v.p j) ≠ t+1) : v.g (v.old j h) = j :=
  Classical.choose_spec (v.same j h).exists

theorem original_site (j : Fin n) (h : r (v.p j) ≠ t+1) :
    f (v.old j h) = v.p j := by rw [← v.through,v.restore]

theorem recover (i : Fin m) (h : r (v.p (v.g i)) ≠ t+1) :
    v.old (v.g i) h = i := (v.same _ h).unique (v.restore _ h) rfl

end Layer

end WilliamsSSE.Paper.ShortEdges
end
