import Paper.NamedTable

/-! # Deciding the stationary contribution to a full periodic permutation -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Williams.LagSearch
variable {K : ℕ}

def occurs (r : Reader N) (A : Mat m m) (B : Mat n n) (v : SG.Vector N) : Bool :=
  let H := close (entries r A)
  scan r A B (distance A B) (fun u => decide (v-u ∈ H))

theorem occurs_iff (r : Reader N) (h : PrimitiveGraph A) :
    occurs r A B v = true ↔ Occurs A B N v := by
  simp only [occurs,scan_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,g,q⟩
    have t := bill_mem g (r.charged g)
    have l : Occurs A A N (v-(r.lag g).2) := entries_mem r A q
    simpa using l.add t
  intro p
  obtain ⟨x,y,l⟩ := across p
  refine ⟨x,y,l,?_⟩
  change v - (r.lag l).2 ∈ generated (entries r A)
  rw [computes_group r h,sub_eq_add_neg]
  exact p.add (bill_mem l (r.charged l)).neg

def prescribed (r : Reader N) (x : Rep A B) : SG.Vector N :=
  let t := r.lag x.lag
  t.2 - (x.a+t.1) • r.clock A

theorem prescribed_spec (r : Reader N) (x : Rep A B)
    {e : D B ≃ₗ[ℤ] D A} (h : Models e.toLinearMap x.U x.a) :
    VectorOf N e.toLinearMap (prescribed r x) := by
  unfold prescribed
  rw [r.exact_clock]
  exact represented (h.raise _) (r.exact_lag x.lag)

end WilliamsSSE.Paper.Named
end
