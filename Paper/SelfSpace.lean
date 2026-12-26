import Paper.SelfPermutation

/-! # Right multiplication on simultaneous tests -/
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

abbrev Space (A : Mat m m) (r : Fin m → P) (q : ℕ) :=
  Set.range (fun x : endos A r q => view A x.val)

def state (x : endos A r q) : Space A r q := ⟨_,x,rfl⟩

theorem onto (A : Mat m m) (r : Fin m → P) (q : ℕ) :
    Function.Surjective (state (A := A) (r := r) (q := q)) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

def step (x : endos A r q) (u : Space A r q) : Space A r q :=
  ⟨{Z | x.val * Z ∈ u.val},by
    obtain ⟨y,e⟩ := u.property
    refine ⟨y*x,?_⟩
    rw [← e]
    ext Z
    change (∀ u : Mark A, Lifts u.B u.B (ints u.V * (y.val*x.val*Z) * ints u.U)) ↔
      ∀ u : Mark A, Lifts u.B u.B (ints u.V * (y.val*(x.val*Z)) * ints u.U)
    rw [Matrix.mul_assoc y.val]⟩

theorem act (x y : endos A r q) :
    step y (state x) = state (x*y) := by
  apply Subtype.ext
  ext Z
  change (∀ u : Mark A, Lifts u.B u.B (ints u.V * (x.val*(y.val*Z)) * ints u.U)) ↔
    ∀ u : Mark A, Lifts u.B u.B (ints u.V * (x.val*y.val*Z) * ints u.U)
  rw [Matrix.mul_assoc x.val]

theorem future {x y : endos A r q} (e : state x = state y) (z : endos A r q) :
    state (x*z) = state (y*z) := by rw [← act,e,act]

theorem step_mul (x y : endos A r q) (u : Space A r q) :
    step (x*y) u = step y (step x u) := by
  obtain ⟨z,rfl⟩ := onto A r q u
  rw [act,act,act,mul_assoc]

theorem step_delay (x : endos A r q) (k : ℕ) (h : x.val = ints A ^ k) (u : Space A r q) :
    step x u = u := by
  obtain ⟨y,rfl⟩ := onto A r q u
  rw [act]
  apply Subtype.ext
  change view A (y.val * x.val) = view A y.val
  rw [h,← intertwine (forward y),shift]

theorem undo {x y : endos A r q} {k : ℕ} (h : Pair A A r r q x.val y.val k) :
    Function.LeftInverse (step y) (step x) := by
  intro u
  rw [← step_mul]
  exact step_delay _ _ h.lag.first u

end WilliamsSSE.Paper.SelfAction
end
