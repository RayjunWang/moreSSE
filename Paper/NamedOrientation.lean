import Paper.NamedBright

/-! # An ordered lag of bounded size from either sign of a small unit -/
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

theorem delayed (a : Frame A r q) (u : Height (ints A^q) c)
    (g : Pair A A r r q W H k) (v : Height W d) (w : Height H d) (k₀ : k ≤ d)
    (l : Plus (ints A^q) W) :
    ∃ i k : ℕ, ∃ U V : Mat m m,
      k ≤ Linear.total m q c d ∧ Lag A A U V k ∧ ints A^i*W=ints U := by
  obtain ⟨t,g₀⟩ := l
  have pos := all_plus_of_good g.raised a.onto a.onto a.fills a.fills
    g.along g.across g₀.good
  have opp := AllPlus.reverse g.raised a.onto a.onto a.fills a.fills g.along g.across pos
  have hm : Fintype.card (Fin m) ≤ m := (Fintype.card_fin m).le
  have x := Linear.nonnegative a a hm hm u u g v w pos
  have y := Linear.nonnegative a a hm hm u u g.rev w v opp
  let T := Linear.clearTime m q c d
  refine ⟨T,T+T+q*k,natural (ints A^T*W),natural (ints A^T*H),?_,?_,(ints_nat x).symm⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left q k₀) _
  rw [← PositiveDelay.lag_iff,ints_nat x,ints_nat y]
  exact g.lag.delay T T

theorem orient (a : Frame A r q) (u : Height (ints A^q) c)
    (b : Bright (ints A^q)) (t : Linear.Small A A r r q d W) :
    ∃ i k : ℕ, ∃ U V : Mat m m,
      k ≤ Linear.total m q c d ∧ Lag A A U V k ∧ Either (ints A^i*W) (ints U) := by
  obtain ⟨k,H,g,k₀,v,w⟩ := t
  rcases signs b b g.raised.forward g.raised.first g.raised.second with l|l
  · obtain ⟨i,k,U,V,h,p,f⟩ := delayed a u g v w k₀ l
    exact ⟨i,k,U,V,h,p,.inl f⟩
  obtain ⟨i,k,U,V,h,p,f⟩ := delayed a u (negative g) (height_neg v) (height_neg w) k₀ l
  rw [Matrix.mul_neg] at f
  exact ⟨i,k,U,V,h,p,.inr (by rw [← f,neg_neg])⟩

end WilliamsSSE.Paper.Named
end
