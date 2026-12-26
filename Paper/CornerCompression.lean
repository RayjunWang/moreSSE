import Paper.CornerSeed
import Paper.RoutePrescribed

/-! # Preserving any finite tuple with bounded clearing and bounded path length -/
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

def Sized (w : Reduction Λ Ω π z h)
    (b : Basis (Fin n₀) ℚ (part (π e))) (c : Basis (Fin n₀) ℚ (part (π f)))
    (o' : Basis (Fin s₀) ℚ F) (ℓ m k : ℕ) (p : Pair Λ z e f) :=
  Cleared Λ z k p.forward p.back ∧
    ∃ j ≤ m, ∃ u : (Local.Mat n₀)ˣ, (u:Local.Mat n₀) = (w.down p).matrix b c ∧
      Frames.Through ℓ j (Local.uniform (model o' c)) (Local.uniform (model o' b)) u

omit [Algebra ℚ E] in
theorem preserve (w : Reduction Λ Ω π z h) (O' : Object Ω (π z) (π e))
    (σ : Loop O →* G) (v : Loop O) (a : All T)
    (hm : Forms.Fits M ℓ) (t : Forms.Fits d ℓ)
    (x : Forms.Vertex M (model o' c)) (y : Forms.Vertex M (model o' b))
    (g : List (Local.Step s₀ n₀)) (eg : g = Local.links (Local.coeff o' (π z)) d n₀ M)
    (p : Pair Λ z e f) (r : Cleared Λ z k p.forward p.back)
    (q : route g (model o' c) (model o' b) =
      some ((w.down p).matrix b c,(w.down p).flip.matrix c b))
    (f : ∀ u ∈ T, Controlled ((projection O' b).comp (w.drop O O'))
        (listSet (generators g (model o' b))) k u) :
    ∃ j, σ j = σ v ∧ Sized w b c o' ℓ
      (Local.budget (Forms.tuples s₀ n₀ M).length (Nat.card G))
      ((Nat.card G+1)*k) (p.adjust j) := by
  subst g
  obtain ⟨l,z,n,u,m,h,t,e,s⟩ := Local.prescribed (π:=(projection O' b).comp (w.drop O O'))
    hm t x y q (fun j a => (f j a).1) (a σ v)
  have c₀ := word l (fun j a => (f j (z j a)).2)
  have a₀ := c₀.join r O.central
  refine ⟨l.prod,u,?_,m,h,t,?_,s⟩
  · rw [Nat.succ_mul]
    exact a₀.mono w.mem (Nat.add_le_add_right (Nat.mul_le_mul_right _ n.le) _)
  rw [adjust_matrix O' w b c p]
  exact e

end WilliamsSSE.Paper.Corner
end
