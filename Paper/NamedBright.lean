import Paper.NamedUnoriented

/-! # Every saturated primitive power is positive -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open WilliamsSSE.Linear
variable {R : Type} [PartialOrder R] [Fintype R] [DecidableEq R]
  {r : Fin m → R} {W H : ZMat m m}

theorem bright (p : PrimitiveGraph A) (a : 0<q) (h : Saturated (ints A^q)) :
    Bright (ints A^q) := by
  obtain ⟨e,j,_,t⟩ := p
  have b : Bright (ints A ^ j) := by
    rw [← ints_pow]
    intro i l
    rw [ints_apply]
    exact_mod_cast Nat.pos_of_ne_zero (t i l)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  intro i l
  apply h.down j
  rw [← pow_mul,mul_comm,pow_mul]
  exact b.pow q i l

theorem unrestricted (h : Bright (ints A^q)) (W : ZMat m m) :
    PositiveDelay.Allowed (phase (ints A^q)) (phase (ints A^q)) W := by
  intro i j g
  exact (g ((phase_filled (C:=ints A^q) (show Saturated (ints A^q) from
    ⟨h.good,fun x => h x x,fun a b c _ _ => h a c⟩)).supp.forces i j (h i j))).elim

omit [Fintype R] [DecidableEq R] in
theorem negative (g : Pair A A r r q W H k) : Pair A A r r q (-W) (-H) k := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [Matrix.mul_neg,Matrix.neg_mul,g.lag.forward]
  · rw [Matrix.mul_neg,Matrix.neg_mul,g.lag.reverse]
  · rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,g.lag.first]
  · rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,g.lag.second]
  · intro i j h
    rw [neg_apply,g.along i j h,neg_zero]
  intro i j h
  rw [neg_apply,g.across i j h,neg_zero]

theorem height_neg (p : Height W d) : Height (-W) d := by
  intro i j
  rw [neg_apply,abs_neg]
  exact p i j

end WilliamsSSE.Paper.Named
end
