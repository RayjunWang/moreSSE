import Paper.CornerJoint

/-! # Composition of a selected map with a word in the lifted source loops -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}
open Module WilliamsSSE.Lattice
variable {K : Submodule ℚ E} {H B r : ℕ}
variable {G : Type} [Group G] [Finite G]
  {A : Subgroup G} {S T : Set (Loop O)} {O' : Object Ω (π z) (π e)}
open WilliamsSSE.Paper.Routes
variable [Algebra ℚ F] {d ℓ N L M d₀ r₀ s₀ n₀ : ℕ}
  {o' : Basis (Fin s₀) ℚ F} {b : Basis (Fin n₀) ℚ (part (π e))}
variable {c : Basis (Fin n₀) ℚ (part (π f))}

omit [Algebra ℚ E] [Algebra ℚ F] in
theorem Cleared.mono (p : Cleared Λ z n x y) (a : z ∈ Λ) (v : n ≤ m) :
    Cleared Λ z m x y :=
  ⟨At.mono a (show At Λ z n x from p.1) v,At.mono a (show At Λ z n y from p.2) v⟩

omit [Algebra ℚ E] [Algebra ℚ F] in
theorem word (l : List (Loop O)) (t : ∀ v ∈ l, Cleared Λ z k v.val.forward v.val.back) :
    Cleared Λ z (l.length*k) l.prod.val.forward l.prod.val.back := by
  induction l with
  | nil =>
    change Cleared Λ z (0*k) e e
    simpa [Cleared] using O.mem
  | cons x l ih =>
    have w := ih fun v h => t v (List.mem_cons_of_mem _ h)
    rw [List.length_cons,Nat.succ_mul,List.prod_cons]
    exact w.join (t x List.mem_cons_self) O.central

def Pair.adjust (p : Pair Λ z e f) (v : Loop O) := v.val.join O.central p

omit [Algebra ℚ E] in
theorem same_matrix {a b c d : F} (u : Basis (Fin n₀) ℚ (part a)) (v : Basis (Fin n₀) ℚ (part b))
    (p : Arrow a b c) (q : Arrow a b d) (t : c=d) : array u v p = array u v q := by
  cases t
  rfl

omit [Algebra ℚ E] in
theorem adjust_matrix (O' : Object Ω (π z) (π e)) (w : Reduction Λ Ω π z h)
    (b : Basis (Fin n₀) ℚ (part (π e))) (c : Basis (Fin n₀) ℚ (part (π f)))
    (p : Pair Λ z e f) (v : Loop O) :
    (w.down (p.adjust v)).matrix b c =
      (w.down p).matrix b c * projection O' b (w.drop O O' v) := by
  change _ = array b c (w.down p).src * array b b (w.down v.val).src
  rw [multiply]
  have t : π (p.adjust v).forward = π v.val.forward * π p.forward := map_mul ..
  exact same_matrix b c _ _ t

end WilliamsSSE.Paper.Corner
end
