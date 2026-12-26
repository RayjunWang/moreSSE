import Paper.SelfImage

/-! # A finite bound for a simultaneous test state -/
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

theorem shrink (a : Frame A r q) (g : Dense a d) (x : endos A r q)
    [Fintype (Space A r q)] :
    ∃ y ∈ seed A r q (radius m d (Fintype.card (Space A r q))),
      state y = state x := by
  classical
  have : Finite (Equiv.Perm (Space A r q))ᵐᵒᵖ :=
    Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
  obtain ⟨z,h,e⟩ := g _ (image A r q) (image_delay a) x
  let R (n : ℕ) := seed A r q (radius m d n)
  have inc : Monotone R := by
    intro i j p t v
    exact Linear.Small.mono v (radius_mono _ _ p)
  have ad : ∀ n, ∀ y ∈ R n, ∀ t ∈ seed A r q d, y*t ∈ R (n+1) := by
    intro n y v t w
    exact Linear.Small.mul v w (Fintype.card_fin _).le
  obtain ⟨y,p,l⟩ := Arithmetic.shrink _ R inc (Linear.base A r q) ad (image A r q)
    (state 1) h
  rw [e] at l
  change step y (state 1) = step x (state 1) at l
  rw [act,act,one_mul,one_mul] at l
  exact ⟨y,p,l⟩


def span (m d K : ℕ) := radius m d (2^m * K^K)
def size (m d K : ℕ) := Linear.grow m (span m d K) d

variable [Fintype P] [Fintype E]

theorem compress (c : Classifier A E) (a : Frame A r q) (hq : 0 < q)
    (g : Dense a d) (x : endos A r q) :
    ∃ y ∈ seed A r q (span m d (Fintype.card E)), view A y.val = view A x.val := by
  classical
  obtain ⟨f,h⟩ := distinguish c a hq
  let _ : Fintype (Space A r q) := Fintype.ofInjective f h
  have b : Fintype.card (Space A r q) ≤ 2^m * (Fintype.card E)^(Fintype.card E) := by
    apply (Fintype.card_le_of_injective f h).trans
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fun]
  obtain ⟨y,p,u⟩ := shrink a g x
  exact ⟨y,Linear.Small.mono p (radius_mono _ _ b),congrArg Subtype.val u⟩

end WilliamsSSE.Paper.SelfAction
end
