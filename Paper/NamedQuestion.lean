import Paper.NamedWidth

/-! # Factor the existential question through complete tables -/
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

def By (e : D B ≃ₗ[ℤ] D A) (xs : List (Request m n)) :=
  ∃ (k : ℕ) (P : Mat m n) (f : Moves A B), Delayed A B k P f ∧
    Models e.toLinearMap P k ∧ Responds f xs

theorem by_iff (h : width xs ≤ N) :
    By e xs ↔ ∃ (t : Table N A B) (g : passes t=true),
      agrees t xs=true ∧ Induces e (unpack t g) := by
  constructor
  · rintro ⟨k,P,f,w,l,r⟩
    obtain ⟨t,g,eq⟩ := all_tables (inspect N f)
    exact ⟨t,g,(agrees_iff t g xs).mpr (eq.symm ▸ (responds_iff h f).mp r),
      k,P,f,w,l,eq.symm⟩
  rintro ⟨t,g,r,k,P,f,w,l,s⟩
  refine ⟨k,P,f,w,l,(responds_iff h f).mpr ?_⟩
  rw [s]
  exact (agrees_iff t g xs).mp r

def allow (A : Mat m m) (B : Mat n n) (xs : List (Request m n))
    (test : SG.Vector N → Bool) : Bool :=
  letI := tables N A B
  LagSearch.anyYes fun t : Table N A B => passes t && agrees t xs && test (tablePrice t)

theorem allow_iff (test : SG.Vector N → Bool) :
    allow A B xs test=true ↔ ∃ (t : Table N A B) (h : passes t=true),
      agrees t xs=true ∧ test ((SG.plan N).value (unpack t h))=true := by
  simp only [allow,LagSearch.any_iff,Bool.and_eq_true]
  constructor
  · rintro ⟨t,⟨h,r⟩,p⟩
    exact ⟨t,h,r,by rw [← tablePrice_eq t h];exact p⟩
  rintro ⟨t,h,r,p⟩
  exact ⟨t,⟨h,r⟩,by rw [tablePrice_eq t h];exact p⟩

end WilliamsSSE.Paper.Named
end
