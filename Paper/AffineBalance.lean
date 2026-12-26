import Paper.SelfOrbits

/-! # Affine coordinates on marked classes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}

structure Labels (A : Matrix I I ℕ) where
  G : Type
  [sum : AddCommGroup G]
  [finite : Finite G]
  c : Classifier A G

attribute [instance] Labels.sum Labels.finite

def EqualSums (a : Labels A) (x y z w : Mark A) :=
  a.c.pay x + a.c.pay y = a.c.pay z + a.c.pay w

def Preserves (a : Labels A) (b : Labels B) (s : Lag A B U V k) :=
  ∀ x y z w : Mark B, EqualSums b x y z w →
    EqualSums a (pre s x) (pre s y) (pre s z) (pre s w)

theorem just_one (a : Labels A) (b : Labels B) (s : Lag A B U V k)
    (e : ∀ x y : Mark B, b.c.pay x=b.c.pay y) : Preserves a b s := by
  have f (x y : Mark B) : a.c.pay (pre s x)=a.c.pay (pre s y) :=
    (a.c.test _ _).mp ((same_pre s x y).mpr ((b.c.test _ _).mpr (e x y)))
  intro x y z w _
  exact congrArg₂ (·+·) (f x z) (f y w)

theorem replace {x y z w x' y' z' w' : Mark A} (a : Labels A)
    (p : Same x x') (q : Same y y') (r : Same z z') (s : Same w w') :
    EqualSums a x y z w ↔ EqualSums a x' y' z' w' := by
  rw [EqualSums,EqualSums,(a.c.test _ _).mp p,(a.c.test _ _).mp q,
    (a.c.test _ _).mp r,(a.c.test _ _).mp s]

theorem unchanged {U' : Matrix I J ℕ} {V' : Matrix J I ℕ} (a : Labels A) (b : Labels B)
    {s : Lag A B U V k} {t : Lag A B U' V' n}
    (e : ∀ x, Same (pre s x) (pre t x)) (h : Preserves a b t) :
    Preserves a b s :=
  fun x y z w f => (replace a (e x) (e y) (e z) (e w)).mpr (h x y z w f)

end WilliamsSSE.Paper.AffineLabels
end
