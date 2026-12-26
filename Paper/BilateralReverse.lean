import Paper.BilateralMatrix

/-!
# Time reversal of an alphabet and a code
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

def Graph.back (G : Graph) : Graph where
  V := G.V
  edge i j := G.edge j i

def reflect (x : G.X) : G.back.X :=
  ⟨fun i => x.val (-i), fun i => by
    change G.edge (x.val (-(i+1))) (x.val (-i))
    simpa only [show -(i+1)+1 = -i by omega] using x.property (-(i+1))⟩

theorem reflect_twice (x : G.X) : reflect (reflect x) = x := by
  apply Subtype.ext
  funext i
  exact congrArg x.val (neg_neg i)

def reverseTime (G : Graph) : G.X ≃ G.back.X where
  toFun := reflect
  invFun := reflect (G:=G.back)
  left_inv := reflect_twice
  right_inv := reflect_twice (G:=G.back)

theorem reflect_move (x : G.X) (k : ℤ) :
    reflect (shift x k) = shift (reflect x) (-k) := by
  apply Subtype.ext
  funext i
  exact congrArg x.val (show k + -i = -(-k+i) by omega)

def Code.flip (C : Code G H) : Code G.back H.back where
  e := (reverseTime G).symm.trans (C.e.trans (reverseTime H))
  time x k := by
    change reflect (C.e (reflect (shift x k))) = shift (reflect (C.e (reflect x))) k
    rw [reflect_move]
    apply (congrArg (reflect (G := H)) (C.time (reflect x) (-k))).trans
    exact (reflect_move (C.e (reflect x)) (-k)).trans
      (congrArg (shift (reflect (C.e (reflect x)))) (neg_neg k))

theorem Code.Reads.flip {C : Code G H} (h : C.Reads m n) : C.flip.Reads n m := by
  intro x y w
  have t : Window m n (reflect x) (reflect y) :=
    fun i p q => w (-i) (by omega) (by omega)
  have z := h (reflect x) (reflect y) t
  change (C.e (reflect x)).val (-0) = (C.e (reflect y)).val (-0)
  rwa [neg_zero]

theorem original (t : Williams.Subdivision.SSE G.back.M H.back.M) :
    Williams.Subdivision.SSE G.M H.M :=
  t.dual

end WilliamsSSE.Paper.Conjugacy
end
