import Paper.ShortNames

/-!
# Recovering a full edge name from its final numbered step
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

variable {m' : ℕ} {Q : Matrix (Fin n) (Fin n) Z}
  {e : Fin m ≃ Vertex H P} {f : Fin m' ≃ Vertex H Q}


theorem end_name (v : Interior H P) (w : Interior H Q) (j : Fin n) (b c : ℕ)
    (g : b < weight (.inr v) (.inl j)) (h : c < weight (.inr w) (.inl j))
    (k : site (.inr v) = site (.inr w)) (a : v.1.2.val = w.1.2.val) :
    name (.inr v) = name (.inr w) ∧ b = c := by
  obtain ⟨t,r,rfl⟩ := (finish _ _ _).mp g
  obtain ⟨s,p,rfl⟩ := (finish _ _ _).mp h
  obtain ⟨q,d⟩ := (coordinates _ _).mp k
  change v.2.val + 1 = w.2.val + 1 at q
  have e : v.1.1.1 = w.1.1.1 := Prod.ext d (r.trans p.symm)
  have l : v.1.1.2.val = w.1.1.2.val := by omega
  exact ⟨congrArg Sum.inr (Prod.ext e (Prod.ext (congrArg Nat.succ l)
    (Prod.ext a q))),rfl⟩

theorem back (x y : Vertex H P) (w z : Vertex H Q) (b c : ℕ)
    (g : b < weight x y) (h : c < weight w z)
    (k : site x = site w) (a : key x y b = key w z c)
    (s : name y = name z) : name x = name w ∧ b = c := by
  rcases y with j|v <;> rcases z with i|t
  · obtain rfl : j = i := Sum.inl.inj s
    rcases x with l|p
    · obtain rfl := at_start _ _ k
      exact ⟨rfl,a⟩
    rcases w with r|q
    · have e := (coordinates _ _).mp k
      simp [pos] at e
    exact end_name p q j b c g h k a
  · contradiction
  · contradiction
  · obtain ⟨rfl,rfl⟩ := (into _ _ _).mp g
    obtain ⟨rfl,rfl⟩ := (into _ _ _).mp h
    rw [name_prev,name_prev,s]
    exact ⟨rfl,rfl⟩

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
