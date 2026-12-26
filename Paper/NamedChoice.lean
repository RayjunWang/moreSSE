import Paper.NamedQuestion

/-! # An executable pair of tests for named periodic data -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open Decoration
variable {xs : List (Request m n)} {e : D B ≃ₗ[ℤ] D A}

def variableAction (A : Mat m m) (B : Mat n n) (xs : List (Request m n)) : Bool :=
  allow A B xs (occurs (reader (window xs)) A B)

def fixedAction (x : Rep A B) (xs : List (Request m n)) : Bool :=
  allow A B xs fun v => decide (prescribed (reader (window xs)) x=v)

theorem variable_iff (a : PrimitiveGraph A) (b : PrimitiveGraph B) (g : ¬ (m=1 ∧ A=1)) :
    variableAction A B xs=true ↔ ∃ e : D B ≃ₗ[ℤ] D A, Ordered e ∧ By e xs := by
  have z : width xs ≤ window xs := le_max_right _ _
  rw [variableAction,allow_iff]
  constructor
  · rintro ⟨t,h,r,q⟩
    obtain ⟨e,u,f⟩ := (variable_matches (reader _) a b (tail a g xs) (unpack t h)).mp q
    exact ⟨e,u,(by_iff z).mpr ⟨t,h,r,f⟩⟩
  rintro ⟨e,u,w⟩
  obtain ⟨t,h,r,f⟩ := (by_iff z).mp w
  exact ⟨t,h,r,(variable_matches (reader _) a b (tail a g xs) (unpack t h)).mpr ⟨e,u,f⟩⟩

theorem fixed_iff (a : PrimitiveGraph A) (b : PrimitiveGraph B) (g : ¬ (m=1 ∧ A=1))
    (x : Rep A B) (o : Ordered e) (s : Models e.toLinearMap x.U x.a) :
    fixedAction x xs=true ↔ By e xs := by
  have z : width xs ≤ window xs := le_max_right _ _
  rw [fixedAction,allow_iff,by_iff z]
  simp only [decide_eq_true_eq]
  exact exists_congr fun t => exists_congr fun h =>
    and_congr_right fun _ => fixed_matches (reader _) a b (tail a g xs) (unpack t h) x o s

end WilliamsSSE.Paper.Named
end
