import Paper.LocalityModule

/-! # Concordance of the direct-limit character with the class on presentations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.PositiveDelay Williams.StationaryTriangles Williams.Components
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Bridge Matrix Polynomial Filter
open WilliamsSSE.Signed (Mat)
open Orbits Periods Transport Layers
variable {M : Type} [AddCommGroup M] [Module Z M]
  {m d n N k K : ℕ} {E : Mat m m} {J : Mat d d}
  {P Q : Matrix (Fin n) (Fin n) Z} {a b : Fin n → M} {e : Fin n ↪ ℕ}
  {a₀ : Fin m → M} {b₀ : Fin d → M} {π : Plan.Match N J E}
open Stationary
variable (p : Model (Bridge.turn (ints E)) a₀) (q : Model (Bridge.turn (ints J)) b₀)

theorem eval_int_mul (U : ZMat m d) (v : Column d) :
    evInt a₀ (U *ᵥ v) = evInt (Marks.cols a₀ (cm U)) v := by
  have t : Polynomial.C ∘ (U *ᵥ v) = cm U *ᵥ (Polynomial.C ∘ v) := by
    funext i
    simp [cm,mulVec,dotProduct]
  rw [← evaluate_int,t,ev_mul,evaluate_int]

theorem describe {U : ZMat m d} (w : (X:Z)^k • Marks.cols a₀ (cm U) = b₀) :
    Describes (identification p q).toLinearMap U k := by
  intro i v
  apply (realization p).injective
  change realization p (identification p q _) = _
  rw [through,realize_at,realize_at,pow_add,mul_smul,eval_int_mul,← w]
  simp [evInt,Finset.smul_sum,smul_comm ((X:Z)^k)]

theorem price_eq_vector (N : ℕ) :
    Bridge.price (SG.rule N) (ints E) (ints J) a₀ b₀ = vector N (stationary p q) := by
  obtain ⟨k,U,c,r⟩ := charged (SG.rule N) p q
  refine vector_unique ⟨U,k,_,describe p q r,c,?_⟩ (vector_spec N (stationary p q))
  rw [timeValue,show ints (1 : Mat m m) = 1 by ext i j; simp [ints,Matrix.one_apply]]
  unfold Bridge.tick
  rw [add_sub_cancel_right]

theorem delta_read (h : 0 < N) (z : SG.Vector N) :
    Delta h J E b₀ a₀ π z ↔
      Obstruction.read h z = Obstruction.delta h (stationary q p) π := by
  obtain ⟨v,r⟩ := path_exists h q p
  rw [sg_comparison r,Obstruction.delta,(Obstruction.read h).injective.eq_iff,
    price_eq_vector q p N]

end WilliamsSSE.Paper.Locality
end
