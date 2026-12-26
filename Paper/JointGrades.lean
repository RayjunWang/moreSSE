import Paper.JointReturn

/-! # Component coordinates of a mark -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

theorem blocks (r : Lag A B U V n) (a : Filtered g g A)
    (_b : Filtered h h B) (x : Filtered g h U) (y : Filtered h g V)
    (u : Recurrent A) (v : Recurrent B) (w : Realizes A B U) (i : ℕ) :
    Realizes (block g i i A) (block h i i B) (matched g h i U) := by
  have t := w.project a u i
  rw [r.label_unique a x y v] at t
  exact t

theorem by_levels (r : Lag A B U V n) (a : Filtered g g A)
    (_b : Filtered h h B) (x : Filtered g h U) (y : Filtered h g V)
    (u : Recurrent A) (v : Recurrent B) (w : Realizes A B U) :
    Realizes (onLevel g g A) (onLevel h h B) (onLevel g h U) :=
  diagonal_realizes (blocks r a _b x y u v w)

def part (a : Filtered g g A) (x : Mark A) (i : ℕ) : Mark (block g i i A) :=
  let b := x.lag.order a
  tagged (recurrent_block b.1 x.live i) (x.lag.restrict a b.1 (advancing _ _) b.2 i)

theorem parts (a : Filtered g g A) (z : Internal g A) (x y : Mark A) :
    Same x y ↔ ∀ i, Same (part a x i) (part a y i) := by
  obtain ⟨b,v⟩ := x.lag.order a
  obtain ⟨c,s⟩ := y.lag.order a
  have u := advancing g x.U
  have p := advancing g y.U
  have l := compose x.lag.flip y.lag
  constructor
  · intro w i
    have r := blocks l b c (v.mul p) (s.mul u) x.live y.live w i
    rw [matched_mul i v p] at r
    exact r
  · intro q
    refine ordered_extension l x.live y.live b c (v.mul p) (s.mul u)
      (x.lag.move_internal a u v z x.live) (y.lag.move_internal a p s z y.live) ?_
    intro i
    rw [matched_mul i v p]
    exact q i

theorem same_empty (t : IsEmpty I) (x y : Mark A) : Same x y := by
  have z (x : Mark A) (i : x.target) : False := isEmptyElim (x.lag.column x.live i).choose
  exact empty_realizes (z x) (z y)

theorem fin_parts (a : Filtered g g A) (z : Internal g A) (v : ∀ i, g i < n)
    (x y : Mark A) : Same x y ↔ ∀ i : Fin n, Same (part a x i) (part a y i) := by
  rw [parts a z]
  refine ⟨fun f i => f i,fun f i => ?_⟩
  by_cases b : i < n
  · exact f ⟨i,b⟩
  exact same_empty (I:=Cell g i) ⟨fun j => b (j.property ▸ v j.val)⟩ _ _

end WilliamsSSE.Paper.Joint
end
