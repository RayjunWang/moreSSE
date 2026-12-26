import Paper.NamedObservations

/-! # The finite image used for endomorphisms of a primitive system -/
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

def bill (N : ℕ) (x : endos A r q) := cls A N (measurable N a t b x).choose

theorem bill_eq (x : endos A r q) (h : Seen N A A x.val v) :
    bill a t b N x = cls A N v :=
  (measurable N a t b x).choose_spec.unique h

theorem bill_mul (N : ℕ) (x y : endos A r q) :
    bill a t b N (x*y) = bill a t b N x + bill a t b N y := by
  have p := (measurable N a t b x).choose_spec
  have s := (measurable N a t b y).choose_spec
  rw [bill_eq a t b (x*y) (Seen.add (Linear.forward x) p s),map_add]
  rfl

theorem bill_one (N : ℕ) : bill a t b N 1 = 0 := by
  have e := bill_mul a t b N 1 1
  rw [one_mul] at e
  exact (add_left_cancel (show bill a t b N 1+bill a t b N 1=bill a t b N 1+0 by
    rw [add_zero,← e]))

def observation (N : ℕ) : endos A r q →* Multiplicative (Residue A N) where
  toFun x := Multiplicative.ofAdd (bill a t b N x)
  map_one' := congrArg Multiplicative.ofAdd (bill_one a t b N)
  map_mul' x y := congrArg Multiplicative.ofAdd (bill_mul a t b N x y)

theorem ignored (N : ℕ) : observation a t b N (Linear.tick a)=1 := by
  have h : Seen N A A (Linear.tick a).val (q • timeValue A N) :=
    ⟨0,A^q,Or.inl (by rw [pow_zero,Matrix.one_mul,ints_pow];rfl),
      by rw [ints_pow];exact time_power A N q⟩
  change Multiplicative.ofAdd (bill a t b N _) = 1
  rw [bill_eq a t b _ h,map_nsmul,clock_zero,smul_zero]
  rfl

end WilliamsSSE.Paper.Named
end
