import Paper.ObstructionLaws

/-! # Vanishing and transport at both ends for all decorated words -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
open Periods Orbits Stationary Decoration Obstruction
variable {m n l k N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l} {F : Mat k k}
  {e : D B ≃ₗ[ℤ] D A} {f : D C ≃ₗ[ℤ] D B} {g : D F ≃ₗ[ℤ] D C}
  {p : Plan.Match N A B} {q : Plan.Match N B C} {r : Plan.Match N C F}

theorem zero_on_word (h : 0 < N) (s : StationaryIso e) (w : Induces e p) :
    delta h s p = 0 ∧ omegaClass h s = 0 := by
  have a : delta h s p = 0 := by
    obtain ⟨k,P,u,t,b,rfl⟩ := w
    exact (Obstruction.exact h s _).mpr (vector_unique (vector_spec N s) (t.vector N b))
  rw [← Obstruction.quotient h s p,a]
  exact ⟨rfl,rfl⟩

theorem transport_words (h : 0 < N) (s : StationaryIso e) (t : StationaryIso f)
    (u : StationaryIso g) (x : Induces e p) (y : Induces g r) (q : Plan.Match N B C) :
    delta h ((s.join t).join u) (fun i => ((p i).comp (q i)).comp (r i)) = delta h t q ∧
    QuotientAddGroup.quotientAddEquivOfEq (Obstruction.common h s)
      (omegaClass h ((s.join t).join u)) = omegaClass h t := by
  have a := (zero_on_word h s x).1
  have b := (zero_on_word h u y).1
  have d := Obstruction.compose h (s.join t) u (fun i => (p i).comp (q i)) r
  rw [Obstruction.compose h s t p q,a,b,zero_add,add_zero] at d
  refine ⟨d,?_⟩
  rw [← Obstruction.quotient h ((s.join t).join u)
    (fun i => ((p i).comp (q i)).comp (r i)),d,QuotientAddGroup.quotientAddEquivOfEq_mk,
    Obstruction.quotient]

end WilliamsSSE.Paper.Locality
end
