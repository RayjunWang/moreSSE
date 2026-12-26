import Paper.NamedDense

/-! # Accounting for every time shift in a prescribed stationary map -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}

variable {e : D B ≃ₗ[ℤ] D A}

theorem represented (h : Models e.toLinearMap U i)
    (t : Chain (SG.rule N) (ints A) (ints B) (ints U) v) :
    VectorOf N e.toLinearMap (v-i • timeValue A N) := ⟨_,_,_,h,t,rfl⟩

theorem represented_cost (h : Models e.toLinearMap U i)
    (t : SG.WordCost N A B U v) :
    ∃ j, VectorOf N e.toLinearMap (v-(i+j) • timeValue A N) := by
  obtain ⟨j,q⟩ := t
  exact ⟨j,represented (h.raise j) q⟩

def Occurs (A : Mat m m) (B : Mat n n) (N : ℕ) (v : SG.Vector N) :=
  ∃ e : D B ≃ₗ[ℤ] D A, Ordered e ∧ VectorOf N e.toLinearMap v

theorem occurs_of_lag (p : Lag A B U V k) (t : SG.WordCost N A B U v) :
    ∃ j : ℕ, Occurs A B N (v-j • timeValue A N) := by
  let w : Rep A B := ⟨U,V,k,0,p⟩
  have r : Models (equiv (action w)).toLinearMap U 0 := w.models
  obtain ⟨j,h⟩ := represented_cost r t
  rw [zero_add] at h
  exact ⟨j,_,ordered_equiv _,h⟩

theorem upper {G : AddSubgroup (SG.Vector N)}
    (h : PrimitiveGraph A) (w : Linear.Ready A A q c d)
    (l : Includes A N (Linear.total m q c d) G)
    (p : Occurs A A N v) : v ∈ G := by
  obtain ⟨e,r,b⟩ := p
  obtain ⟨x,u⟩ := r.representative
  obtain ⟨z,o⟩ := SG.exists_cost N x.lag
  obtain ⟨j,g⟩ := represented_cost u o
  rw [vector_unique b g]
  exact G.sub_mem (all_lags h w l x.lag o) (G.nsmul_mem l.1 _)

end WilliamsSSE.Paper.Named
end
