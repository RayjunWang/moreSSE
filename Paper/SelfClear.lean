import Paper.SelfShorten

/-! # Positive representatives of all the shortened self-actions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}
open WilliamsSSE.Linear (endos Frame Pair tick dual forward)
variable {P : Type} [PartialOrder P] {r s : Fin m → P}
open WilliamsSSE.Linear (Dense Near seed radius radius_mono)

variable [Fintype P] [DecidableEq P]

theorem clear (hq : 0 < q) (a : Frame A r q) (g : Frame A s q)
    (u : Linear.Height (ints A^q) b) (h : Linear.Small A A r s q d X)
    (z : ∃ d : ℕ, Good (ints A^d * X)) :
    ∃ l U W, l ≤ Linear.total m q b d ∧ Lag A A U W l ∧ view A (ints U) = view A X := by
  obtain ⟨k,V,h,hk,x,y⟩ := h
  obtain ⟨i,hi⟩ := z
  have p : AllPlus r s (ints A^q) X := by
    have e := one_step_converse (n := i) (a := 0) hq (Nat.add_zero (q*k)) h.lag
      (good_ints A) a.onto g.onto a.fills g.fills h.along
    rw [pow_zero,Matrix.one_mul] at e
    exact e h.across hi
  have j := (Fintype.card_fin m).le
  have f := Linear.nonnegative a g j j u u h x y p
  have p' := AllPlus.reverse h.raised a.onto g.onto a.fills g.fills h.along h.across p
  have v := Linear.nonnegative g a j j u u h.rev y x p'
  let t := Linear.clearTime m q b d
  have l := h.lag.delay t t
  rw [← ints_nat f,← ints_nat v] at l
  refine ⟨_,_,_,Nat.add_le_add_left (Nat.mul_le_mul_left q hk) _,
    Williams.PositiveDelay.lag_iff.mp l,?_⟩
  rw [ints_nat f,shift]

end WilliamsSSE.Paper.SelfAction
end
