import Paper.NamedCovered

/-! # Only the image in a fixed finite group is needed -/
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
variable (a : Frame A r q) (t : Height (ints A^q) c) (b : Bright (ints A^q))

include t b in
theorem all_seen {G : AddSubgroup (SG.Vector N)}
    (l : Includes A N (Linear.total m q c d) G)
    (h : Dense a d) (x : endos A r q) (g : Seen N A A x.val v) : v ∈ G := by
  obtain ⟨y,j,e⟩ := h _ (observation a t b N) (ignored a t b N) x
  obtain ⟨w,w₀,o⟩ := covers a t b l y j
  have u : bill a t b N y = bill a t b N x := congrArg Multiplicative.toAdd e
  exact l.transfer ((bill_eq a t b x g).symm.trans (u.symm.trans o)) w₀

theorem extend_lag {U V : Mat m m} (h : Lag A A U V k) (p : 0<q)
    (r : Bright (ints A^q)) : ints U ∈ endos A (phase (ints A^q)) q := by
  let j := q*k-k
  have e : 0+j+k=q*k := by
    have l := Nat.le_mul_of_pos_left k p
    unfold j
    omega
  have t := (PositiveDelay.lag_iff.mpr h).delay 0 j
  rw [pow_zero,Matrix.one_mul,e] at t
  exact ⟨k,_,t,unrestricted r _,unrestricted r _⟩

theorem all_lags {G : AddSubgroup (SG.Vector N)}
    (h : PrimitiveGraph A) (w : Ready A A q c d)
    (l : Includes A N (Linear.total m q c d) G)
    {U V : Mat m m} (p : Lag A A U V k) (z : SG.WordCost N A A U v) : v ∈ G := by
  have r := bright h w.positive w.left
  let x : endos A (phase (ints A^q)) q := ⟨ints U,extend_lag p w.positive r⟩
  exact all_seen (standard w.left) w.first r l (w.questions w.left).1 x
    (word_seen (i:=0) (.inl (by rw [pow_zero,Matrix.one_mul])) z)

end WilliamsSSE.Paper.Named
end
