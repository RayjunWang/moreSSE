import Paper.NamedSign

/-! # The character of a signed endomorphism modulo a time step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}

abbrev Residue (A : Mat m m) (N : ℕ) :=
  SG.Vector N ⧸ AddSubgroup.zmultiples (timeValue A N)

def cls (A : Mat m m) (N : ℕ) : SG.Vector N →+ Residue A N :=
  QuotientAddGroup.mk' _

theorem clock_zero (A : Mat m m) (N : ℕ) : cls A N (timeValue A N) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)

/-- A nonnegative forward matrix up to global sign and additional time. -/
def Seen (N : ℕ) (A : Mat m m) (B : Mat n n) (X : ZMat m n) (u : SG.Vector N) :=
  ∃ i : ℕ, ∃ U : Mat m n, Either (ints A^i*X) (ints U) ∧
    Chain (SG.rule N) (ints A) (ints B) (ints U) u

theorem Seen.unique (h : Seen N A B X u) (g : Seen N A B X v) :
    cls A N u = cls A N v := by
  obtain ⟨i,U,h₁,h₂⟩ := h
  obtain ⟨j,V,g₁,g₂⟩ := g
  have y := h₁.later j
  rw [add_comm j i] at y
  have e := (y.symm.trans (g₁.later i)).pos
  have t := (time_power A N j).join h₂
  have s := (time_power A N i).join g₂
  rw [← ints_pow,← ints_mul,e,ints_mul,ints_pow] at t
  have w := congrArg (cls A N) (WilliamsSSE.Signed.unique t s)
  simpa only [map_add,map_nsmul,clock_zero,smul_zero,zero_add] using w

theorem Seen.add (l : ints A * X = X * ints B)
    (h : Seen N A B X u) (g : Seen N B D₁ Z v) :
    Seen N A D₁ (X*Z) (u+v) := by
  obtain ⟨i,U,h₁,h₂⟩ := h
  obtain ⟨j,V,g₁,g₂⟩ := g
  refine ⟨i+j,U*V,?_,by rw [ints_mul]; exact h₂.join g₂⟩
  rw [ints_mul,pow_add,Matrix.mul_assoc,← Matrix.mul_assoc (ints A^j),
      intertwine l,Matrix.mul_assoc,← Matrix.mul_assoc]
  exact h₁.mul g₁

end WilliamsSSE.Paper.Named
end
