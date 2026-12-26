import Paper.NormalJointStage
import Paper.LimitArrows

/-!
# Paired normalization from the two primitive input matrices
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open Williams.PositiveDelay Williams.Components Bridge
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

/-- One set of pins works for every sufficiently large dyadic stage. -/
def Normalizes (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (N : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
    (t : Pin I) (q : Pin J) (P : Matrix (Fin m) (Option I) ℕ)
    (Q : Matrix (Fin n) (Option J) ℕ) (l : ℕ) (h ν R₀ u b : ℝ) (j : ℕ),
    Action.Word A t.graph P ∧ Action.Word B q.graph Q ∧ N ≤ l ∧ Ample l t ∧ Ample l q ∧
    Matched t q h ν R₀ u b j ∧
    ∃ ρ, ∀ᶠ T in atTop, ∃ (p : Parameters t q m N l j h ν R₀ ρ)
      (S U : Scalar) (X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U) (Y : Equipped X p.c),
      Together T A B p Y

theorem normalize {F : Matrix (Fin m) (Fin n) ℕ} {G : Matrix (Fin n) (Fin m) ℕ}
    (w : Lag A B F G k) (a : PrimitiveGraph A) (a' : PrimitiveGraph B)
    (v : ¬(m = 1 ∧ A = 1)) (v' : ¬(n = 1 ∧ B = 1)) (tail : SG.Tail A N) :
    Normalizes A B N := by
  let := a.1
  let := a'.1
  have f : Marker.Full A := ⟨_,Growth.horizon_pos m,(Growth.bounded a le_rfl).resolve_left v⟩
  have f' : Marker.Full B := ⟨_,Growth.horizon_pos n,(Growth.bounded a' le_rfl).resolve_left v'⟩
  obtain ⟨L,H,fl,fh,dl,dh,t,q,P,Q,l,y,s,R,u,b,j,e,e',i,r,r',z⟩ := Perron.joint w f f' N
  exact ⟨L,H,fl,fh,dl,dh,t,q,P,Q,l,y,s,R,u,b,j,e,e',i,r,r',z,
    at_stages w tail i e e' r r' z⟩

theorem paired_normalization {g : Stationary.D A ≃ₗ[ℤ] Stationary.D B}
    (o : Stationary.Ordered g) (a : PrimitiveGraph A) (a' : PrimitiveGraph B)
    (v : ¬(m = 1 ∧ A = 1)) (v' : ¬(n = 1 ∧ B = 1)) (tail : SG.Tail A N) :
    Normalizes A B N := by
  obtain ⟨r,_⟩ := o.inv.representative
  exact normalize r.lag a a' v v' tail

end WilliamsSSE.Paper.Normalization
end
