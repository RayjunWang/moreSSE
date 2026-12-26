import Paper.DilationMove
import Paper.DilationLift

/-! # The substitution of a generator as periodic data on the coloured cycle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
variable {M : Type} [AddCommGroup M] [Module Z M] {g : Fin m → M} {x : M}
  {f : Fin 2 → M}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Rotation (ids F L D)

def mult (a : Z) : M →ₗ[Z] M := a • (LinearMap.id : M →ₗ[Z] M)

theorem invertible (p : Model (base c j) f) :
    Function.Bijective (mult (M:=M) (y c)) := by
  have h (x : M) : y c^(j+1) • x = x := by
    obtain ⟨u,rfl⟩ := p.spans x
    simp only [Marks.ev,Fin.sum_univ_two,at_one p,smul_zero,add_zero]
    rw [smul_comm,scalar_time p]
  have a : Function.LeftInverse (mult (M:=M) (y c^j)) (mult (y c)) := by
    intro x
    change y c^j • y c • x = x
    rw [← mul_smul,← pow_succ,h]
  have b : Function.RightInverse (mult (M:=M) (y c^j)) (mult (y c)) := by
    intro x
    change y c • y c^j • x = x
    rw [← mul_smul,← pow_succ',h]
  exact ⟨a.injective,b.surjective⟩

theorem layer_based (c j : ℕ) : Elementary.layer (base c j) 0 = 1 := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [base,F,Elementary.layer,y]

theorem price_scale (c : ℕ) (r : 0 < j) (hn : 0 < N) :
    (Layers.encode hn ((SG.plan N).price (motion c (j+1)))).val =
      push (scale c N) (rot N j) := by
  have p := Bridge.canonical (base c j)
  have a := model p
  have b := invertible p
  have v := Phase.names_model a b
  rw [← motion_price a v]
  have z := Layers.compare_action hn (Nat.lt_succ_self N) (layer_based c j) p b
    (lift p ((N+1)+(N+1))) a
  have t : N ≤ (N+1)+(N+1) := by omega
  exact z.trans ((congrArg (push (downgrade t)) (read p (by omega) r)).trans
    (down_rot c j t))

end WilliamsSSE.Paper.Dilation
end
