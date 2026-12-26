import Paper.CutPrimitive

/-! # A delay companion with a primitive core -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ConnectedCut
open Williams Williams.Components Williams.Subdivision Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {F : ℕ → Matrix I I ℕ} {e : Expansion F} {m n k p : ℕ}
  {B : Matrix J J ℕ} {U : Matrix (I ⊕ e.R) J ℕ} {V : Matrix J (I ⊕ e.R) ℕ}

open WilliamsSSE.Bridge Williams.PositiveDelay WilliamsSSE.Delay
open WilliamsSSE.Phase
open Signed (Mat)
variable {M : Type} [AddCommGroup M] [Module Z M] {g : I → M}
  {A : Mat m m} {u : Fin m → M} {P : Matrix I I Z} {H : ℕ}

theorem trim_expansion {i : I} (s : Star F i) (e : Expansion F) (f : Fin m ≃ I ⊕ e.R)
    (d : Model (turn (ints (e.graph.submatrix f f))) u) :
    ∃ (n : ℕ) (B : Mat n n) (v : Fin n → M), PrimitiveGraph B ∧
      Model (turn (ints B)) v ∧ Route B (e.graph.submatrix f f) v u := by
  let C : Square := ⟨_,e.graph.submatrix f f⟩
  let Y := Partners.trim C
  obtain ⟨W,w⟩ := word_of_sse ((finite_chain _ _).mp Y.path)
  obtain ⟨_,_,h,_⟩ := Actions.inverse_word w
  have r := Route.forward u w
  refine ⟨_,Y.graph.2,_,?_,r.model d,r.symm d⟩
  have a := Corners.lag_change h f.symm (Equiv.refl _)
  change Lag ((e.graph.submatrix f f).submatrix f.symm f.symm) Y.graph.2 _ _ _ at a
  rw [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] at a
  exact s.primitive a Y.live

theorem model_at {i : I} (s : Star F i) (r : Rail.Reads F P)
    (d : Model P g) (w : Fits H P) (o : Fin m ≃ Site H I) :
    ∃ (n : ℕ) (B : Mat n n) (v : Fin n → M) (C : Mat m m),
      ints C = (companion H P).submatrix o o ∧ PrimitiveGraph B ∧
      Model (turn (ints B)) v ∧ Route B C v (labels H g ∘ o) := by
  let e := Rail.station (r.small w)
  let f := o.trans (Rail.space H I).symm
  let C := e.graph.submatrix f f
  have l : ints C = (companion H P).submatrix o o := by
    rw [← Rail.home_graph r (r.small w)]
    rfl
  have b := Calm.numbered (Delay.model w d) o
  rw [← l] at b
  obtain ⟨n,B,v,t,q,u⟩ := trim_expansion s e f b
  exact ⟨n,B,v,C,l,t,q,u⟩

end WilliamsSSE.Paper.ConnectedCut
end
