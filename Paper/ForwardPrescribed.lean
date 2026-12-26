import Paper.ForwardPivot

/-! # Signed paths and the marked primitive realization test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.PositiveDelay Williams.StationaryTriangles Williams.Components
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Bridge Matrix Polynomial
open WilliamsSSE.Signed (Mat)
open Orbits Periods Transport Locality
variable {M : Type} [AddCommGroup M] [Module Z M]
  {m d n N k K : ℕ} {E : Mat m m} {J : Mat d d}
  {P Q : Matrix (Fin n) (Fin n) Z} {a b : Fin n → M} {e : Fin n ↪ ℕ}
  {a₀ : Fin m → M} {b₀ : Fin d → M} {π : Plan.Match N E J}
  {H l : ℕ} {v w : SG.Vector N}

open Stationary Decoration

theorem comparison_path {h : 0 < N}
    (p : Transport.Path h M (ints E) (ints J) a₀ b₀ v w) (q : Plan.Match N E J) :
    delta h (stationary p.models.2 p.models.1) q =
      symbols h ((SG.plan N).value q) - symbols h w := by
  unfold delta Obstruction.delta
  erw [Plan.value_inverse (SG.plan N) q,← price_eq_vector,Bridge.price_neg _ p.models.1 p.models.2,p.sg]
  rw [symbols,symbols,map_sub]

theorem primitive {g : D E ≃ₗ[ℤ] D J} (h : 0 < N) (u : PrimitiveGraph E)
    (t : PrimitiveGraph J) (l : SG.Tail E N) (s : Ordered g) :
    (WordAction g.symm ↔ omegaClass h (g:=g) s.1 = 0) ∧
    ∀ q : Plan.Match N E J, Induces g.symm q ↔ delta h (g:=g) s.1 q = 0 := by
  have r : StationaryIso g := s.1
  obtain ⟨v,w,_⟩ := signed r N
  obtain ⟨x,y⟩ := realization u t l s w
  refine ⟨x.trans ?_,fun q => (y q).trans ?_⟩
  · rw [modulo h r w,QuotientAddGroup.eq_zero_iff,AddSubgroup.neg_mem_iff,
      Obstruction.common h r,symbols,Obstruction.read_mem,AddSubgroup.neg_mem_iff]
  erw [inverse h r q,neg_eq_zero,Obstruction.exact h (back r) q,
    ← vector_unique w (vector_spec N (back r))]

end WilliamsSSE.Paper.Forward
end
