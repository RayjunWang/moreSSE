import Paper.ShortChart

/-!
# Private names independent of the presentation polynomial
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


/-- Record the two endpoints, the length, the parallel edge number, and
the elapsed time, or just the name of an original vertex. -/
abbrev Name (n : ℕ) := Fin n ⊕ ((Fin n × Fin n) × ℕ × ℕ × ℕ)

def name : Vertex H P → Name n
  | .inl i => .inl i
  | .inr v => .inr (v.1.1.1,v.1.1.2.val+1,v.1.2.val,v.2.val+1)

def earlier : Name n → Name n
  | .inl i => .inl i
  | .inr (p,t,r,a) => if a ≤ 1 then .inl p.1 else .inr (p,t,r,a-1)

theorem name_prev (v : Interior H P) :
    name (prev v) = earlier (name (.inr v)) := by
  unfold prev
  split
  · next h => simp [name,earlier,h]
  · next h =>
    have r : ¬v.2.val+1 ≤ 1 := by omega
    rw [name,name,earlier,if_neg r,Nat.sub_add_cancel (show 1 ≤ v.2.val by omega)]
    simp

theorem coordinates (x : Vertex H P) (y : Vertex H Q) :
    site x = site y ↔ pos x = pos y ∧ source x = source y := by
  simp [site,Prod.ext_iff,Subtype.ext_iff]

theorem at_start (x : Vertex H Q) (j : Fin n)
    (w : site (.inl j : Vertex H P) = site x) : x = .inl j := by
  obtain ⟨z,h⟩ := (coordinates _ _).mp w
  rcases x with k|v
  · exact congrArg Sum.inl h.symm
  simp [pos] at z

theorem initial_key (i : Fin n) (y : Vertex H P) (u : ℕ) :
    key (.inl i) y u = u := rfl

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
