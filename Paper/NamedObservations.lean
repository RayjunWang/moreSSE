import Paper.NamedOrientation

/-! # Every signed automorphism has a measurable nonnegative representative -/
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

theorem word_seen (z : Either (ints A^i*X) (ints U)) (g : SG.WordCost N A B U v) :
    Seen N A B X v := by
  obtain ⟨j,t⟩ := g
  exact ⟨j+i,_,z.later j,t⟩

theorem finite_height (W : ZMat m m) : ∃ d, Height W d := by
  let g := fun x : Fin m × Fin m => (W x.1 x.2).natAbs
  refine ⟨Finset.univ.sup g,fun i j => ?_⟩
  have t := Finset.le_sup (f:=g) (Finset.mem_univ (i,j))
  exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr t)

omit [Fintype R] [DecidableEq R] in
theorem small_at (x : endos A r q) : ∃ d, Linear.Small A A r r q d x.val := by
  obtain ⟨k,V,g⟩ := x.property
  obtain ⟨u,l⟩ := finite_height x.val
  obtain ⟨v,j⟩ := finite_height V
  refine ⟨k+u+v,k,V,g,by omega,fun i t => (l i t).trans ?_,fun i t => (j i t).trans ?_⟩
  all_goals omega

theorem measurable (N : ℕ) (a : Frame A r q) (u : Height (ints A^q) c)
    (b : Bright (ints A^q)) (x : endos A r q) :
    ∃ v, Seen N A A x.val v := by
  obtain ⟨_,f⟩ := small_at x
  obtain ⟨_,_,_,_,_,l,p⟩ := orient a u b f
  obtain ⟨v,g⟩ := SG.exists_cost N l
  exact ⟨v,word_seen p g⟩

end WilliamsSSE.Paper.Named
end
