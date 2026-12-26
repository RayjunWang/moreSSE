import Paper.RenewalSurplus
import Paper.OrderAut

/-! # A positive inverse pair gives an ordered stationary action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
variable {u v : Space f} {g : Fin m → Space f} {A U V : Mat m m} {a b : ℕ}


theorem Runs.identity (s : Model (turn (ints A)) g) (p : Runs A g u a U)
    (q : Runs A g v b V) (e : u*v = 1) : ∃ j : ℕ, A^j*(U*V) = A^(j+(b+a)) := by
  have t := q.scale u
  rw [e,show times (1 : Space f) ∘ g = g from funext fun i => one_mul (g i)] at t
  obtain ⟨j,r⟩ := s.returns p.2 t
  exact ⟨j,ints_inj (by rw [ints_mul,ints_mul,ints_pow,ints_pow,r])⟩

theorem positive_action (s : Model (turn (ints A)) g) (hu : u ∈ cone s)
    (hv : v ∈ cone s) (e : u*v = 1) :
    ∃ r : Stationary.Rep A A, Runs A g u r.a r.U := by
  obtain ⟨a,U,hU⟩ := hu
  obtain ⟨b,V,hV⟩ := hv
  obtain ⟨i,t⟩ := hU.identity s hV e
  obtain ⟨j,w⟩ := hV.identity s hU ((mul_comm _ _).trans e)
  have r := hU.raise s (i+j)
  refine ⟨⟨_,V,i+j+(b+a),_,r.1,hV.1,?_,?_⟩,r⟩
  · rw [Matrix.mul_assoc,add_comm i j,pow_add,Matrix.mul_assoc,t,← pow_add,add_assoc]
  rw [← Matrix.mul_assoc,← Components.commute hV.1,Matrix.mul_assoc,pow_add,Matrix.mul_assoc,w,
    ← pow_add,add_comm b a,add_assoc]

theorem actual_price (N : ℕ) (s : Model (turn (ints A)) g)
    (hu : u ∈ cone s) (hv : v ∈ cone s) (e : u*v = 1) :
    ∃ y : Stationary.Actions A A, Stationary.value N y =
      QuotientAddGroup.mk (price (SG.rule N) (ints A) (ints A) g (times u ∘ g)) := by
  obtain ⟨r,w⟩ := positive_action s hu hv e
  obtain ⟨j,h⟩ := adjust_price s w.2 (Stationary.chosen_spec N r)
  refine ⟨Stationary.action r,?_⟩
  rw [Stationary.value_of_cost (x:=r) (Stationary.chosen_spec N r),← h,
    QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff _).mpr
      ((SG.group A N).nsmul_mem (tick_mem _ _) j),add_zero]

end WilliamsSSE.Paper.Renewal
end
