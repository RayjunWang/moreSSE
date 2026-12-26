import Paper.InertRealization

/-! # From an identity on stationary generators to the direct limit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat Chain)
open Matrix
variable {a b c d m n r N : ℕ} [NeZero d]
  {A : Mat m m} {B : Mat n n} {C : Mat r r} {P : Mat m n} {Q : Mat n m}
  {U : Mat m n} {V : Mat n r} {u : Moves A B} {v : Moves B C}
open Bridge Components Stationary
variable {e : D B ≃ₗ[ℤ] D A}

theorem models_identity {P : Mat m m}
    (h : (Polynomial.X:Z)^a • Marks.cols (initial A) (cm (ints P)) = initial A) :
    Models (LinearMap.id : D A →ₗ[ℤ] D A) P a := by
  have b : Model (Bridge.turn (ints A)) (initial A) := canonical _
  obtain ⟨i,j,l,q⟩ := b.agreement (h.trans (b.time a).symm)
  have e : i = j := Nat.add_left_cancel l
  subst j
  intro n y
  rw [Models.id A a n y]
  have f (z : Fin m → ℤ) : atLevel A (n+a+i) (ints A ^ i *ᵥ z) = atLevel A (n+a) z := by
    rw [← ints_pow]; exact raise_by _ _ _
  rw [← f,← f (ints P *ᵥ y),mulVec_mulVec,mulVec_mulVec,ints_pow,q]

theorem inert_identity [Nonempty (Fin m)] (grow : ∃ r, 0 < r ∧ Growth.Double A r)
    (ta : SG.Tail A N) (p : Self N A) (z : (SG.plan N).value p = 0) :
    ∃ (k : ℕ) (P : Mat m m) (u : Moves A A), Delayed A A k P u ∧
      Models (LinearMap.id : D A →ₗ[ℤ] D A) P k ∧ inspect N u = p := by
  have h := Marked.inert grow ta (g:=initial A) (canonical _)
  obtain ⟨v,⟨k,P,w,b⟩,r⟩ := h p z
  exact ⟨k,P,v,w,models_identity b,r⟩

def Induces {N : ℕ} (e : D B ≃ₗ[ℤ] D A) (p : Plan.Match N A B) :=
  ∃ (k : ℕ) (P : Mat m n) (u : Moves A B), Delayed A B k P u ∧
    Models e.toLinearMap P k ∧ inspect N u = p

theorem necessary (h : Ordered e) {p : Plan.Match N A B} (w : Induces e p) :
    vector N (e:=e) h.1 = (SG.plan N).value p := by
  obtain ⟨k,P,u,t,b,rfl⟩ := w
  exact vector_unique (vector_spec N (e:=e) h.1) (t.vector N b)

end WilliamsSSE.Paper.Decoration
end
