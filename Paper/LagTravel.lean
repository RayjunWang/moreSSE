import Paper.LagCore

/-! # Exact transport in both directions, including realizability -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.PositiveDelay Williams.Components
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [LinearOrder I] [LinearOrder J] [LinearOrder K]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {U : Matrix I J ℕ} {V : Matrix J I ℕ} {X : Matrix J K ℕ} {Y : Matrix K J ℕ}
  {k q m n b t : ℕ} {p : Prop}

variable (a : Core A n) (d : Core B n)

theorem outward (h : Lag A B U V k) :
    Lag a.graph d.graph (a.back*U*d.forward) (d.back*(V*a.forward)) (d.time+(k+a.time)) ∧
    (Realizes A B U → Realizes a.graph d.graph (a.back*U*d.forward)) := by
  have t := Actions.compose a.pair.flip h
  exact ⟨Actions.compose t d.pair,fun g => Actions.product t.left
    (Actions.product a.pair.right (Actions.word a.into) g) (Actions.word d.out)⟩

theorem home {R : Matrix a.State d.State ℕ} {S : Matrix d.State a.State ℕ}
    (h : Lag a.graph d.graph R S k) :
    Lag A B (a.forward*R*d.back) (d.forward*(S*a.back)) (d.time+(k+a.time)) ∧
    (Realizes a.graph d.graph R → Realizes A B (a.forward*R*d.back)) := by
  have t := Actions.compose a.pair h
  exact ⟨Actions.compose t d.pair.flip,fun g => Actions.product t.left
    (Actions.product a.pair.left (Actions.word a.out) g) (Actions.word d.into)⟩

end WilliamsSSE.Paper.ShortLag
end
