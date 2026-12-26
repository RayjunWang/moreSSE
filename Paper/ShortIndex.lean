import Paper.ShortCover

/-!
# Reindexing the next common layer, including sites with no preimage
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

abbrev Index (f : Fin m → Fin l) (r : Fin l → ℕ) (t : ℕ) :=
  {x : Fin l // r x ≤ t+1} ⊕ {i : Fin m // t+1 < r (f i)}

def site : Index f r t → Fin l
  | .inl x => x.val
  | .inr i => f i.val

def send (f : Fin m → Fin l) (r : Fin l → ℕ) (t : ℕ) (i : Fin m) : Index f r t :=
  if h : r (f i) ≤ t+1 then .inl ⟨f i,h⟩ else .inr ⟨i,by omega⟩

theorem site_send (i : Fin m) : site (send f r t i) = f i := by
  unfold send
  split <;> rfl

theorem at_base (x : Fin l) (h : r x ≤ t+1) (u : Index f r t) (z : site u = x) :
    u = .inl ⟨x,h⟩ := by
  rcases u with a|i
  · exact congrArg Sum.inl (Subtype.ext z)
  · have e : f i.val = x := z
    have k := i.property
    rw [e] at k
    omega

theorem original (a : Cover A C r t) (j : Index a.loc r t)
    (s : r (site j) ≠ t+1) : ∃! i, send a.loc r t i = j := by
  rcases j with ⟨x,h⟩|⟨u,w⟩
  · change r x ≠ t+1 at s
    obtain ⟨i,e,y⟩ := a.first x (by omega)
    refine ⟨i,at_base x h _ ((site_send _).trans e),?_⟩
    intro k hk
    exact y k ((site_send k).symm.trans (congrArg site hk))
  · refine ⟨u,by simp [send,not_le.mpr w],?_⟩
    intro k hk
    unfold send at hk
    split at hk
    · contradiction
    · exact congrArg Subtype.val (Sum.inr.inj hk)

end Layer

end WilliamsSSE.Paper.ShortEdges
end
