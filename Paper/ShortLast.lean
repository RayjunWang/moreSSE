import Paper.ShortTransition

/-!
# The final arrow records the entire named edge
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

theorem finish (v : Interior H P) (j : Fin n) (u : ℕ) :
    u < weight (.inr v) (.inl j) ↔
    v.2.val+1 = v.1.1.2.val ∧ v.1.1.1.2 = j ∧ u = 0 := by
  simp only [weight,last]
  split
  · next p => simp [p.1,p.2]
  · next p => simp [← and_assoc,p]

theorem visible (x : Vertex H P) (j : Fin n) (u : ℕ)
    (s : u < weight x (.inl j)) : key x (.inl j) u < count P (pos x) (source x) j := by
  rcases x with i|v
  · exact s
  obtain ⟨e,q,_⟩ := (finish v j u).mp s
  rw [pos,e,source,← q]
  exact v.1.2.isLt

theorem determine (v w : Interior H P) (j : Fin n) (u b : ℕ)
    (h : u < weight (.inr v) (.inl j)) (k : b < weight (.inr w) (.inl j))
    (e : site (.inr v) = site (.inr w)) (q : v.1.2.val = w.1.2.val) :
    v = w ∧ u = b := by
  obtain ⟨c,x,rfl⟩ := (finish _ _ _).mp h
  obtain ⟨d,y,rfl⟩ := (finish _ _ _).mp k
  obtain ⟨p,a⟩ := (same_site _ _).mp e
  have t : v.2.val = w.2.val := Nat.succ.inj p
  have name : v.1.1 = w.1.1 :=
    Prod.ext (Prod.ext a (x.trans y.symm)) (Fin.ext (by omega))
  rcases v with ⟨⟨s,i⟩,f⟩
  rcases w with ⟨⟨z,j'⟩,g⟩
  change s = z at name
  subst z
  have e₁ : i = j' := Fin.ext q
  subst j'
  have e₂ : f = g := Fin.ext t
  subst g
  exact ⟨rfl,rfl⟩

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
