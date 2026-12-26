import Paper.ShortHeight

/-!
# The companion realizes the weighted presentation with the specified seeds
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

open Phase.Rail

theorem numbered (o : Fin l ≃ Site H (Fin n)) (p : Valid (castM P))
    (w : Delay.Fits H P) : ∃ D, Companion o P D := by
  have a : Reads (code (castM P)) P := reads P (Equiv.refl _) p
  let U := (station (a.small w)).graph
  let e := (space H (Fin n)).symm
  refine ⟨(U.submatrix e e).submatrix o o,?_⟩
  change (ints (U.submatrix e e)).submatrix o o = _
  rw [show ints (U.submatrix e e) = _ from home_graph a (a.small w)]

theorem Companion.model (e : Companion o P D) (w : Delay.Fits H P) (q : Model P u) :
    Model (Bridge.turn (ints D)) (Delay.labels H u ∘ o) := by
  rw [show ints D = _ from e,Bridge.turn_rename]
  exact (Delay.model w q).renumber o

theorem Companion.access (e : Companion o P D) (p : Valid (castM P))
    (w : Delay.Fits H P) (q : Model P u) :
    Transport.Access D (Delay.labels H u ∘ o) P u := by
  have a : Reads (code (castM P)) P := reads P (Equiv.refl _) p
  let b := station (a.small w)
  let f := (space H (Fin n)).trans o.symm
  have eq : D.submatrix f f = b.graph := by
    apply ints_inj
    change (ints D).submatrix f f = _
    rw [show ints D = _ from e,show ints b.graph = _ from station_graph a (a.small w)]
    ext i j
    simp [f]
  have y := Phase.renumber_route f D (Delay.labels H u ∘ o)
  rw [eq] at y
  refine ⟨e.model w q,p,b,_,y,?_⟩
  rw [seeds_eq]
  funext i
  simp [f,space,Delay.labels,Delay.home]

end WilliamsSSE.Paper.ShortEdges
end
