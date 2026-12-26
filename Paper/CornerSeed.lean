import Paper.CornerAction

/-! # Existence and lifting of the base path, with both clearing bounds -/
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

omit [Algebra ℚ E] in
theorem seed (w : Reduction Λ Ω π z h) (O : Object Λ z e) (W : Object Λ z f)
    (p : Input Ω (π z) o' d r₀)
    (u : BasisSize Ω o' (π e) b N) (v : BasisSize Ω o' (π f) c N)
    (j : Forms.Vertex L (model o' b)) (l : Forms.Vertex L (model o' c))
    (eq : M = Local.total n₀ (Forms.limit s₀ n₀ r₀) d L)
    (hm : Forms.Fits M ℓ) (t : Forms.Fits d ℓ)
    (x : Pair Λ z e f) :
    ∃ y : Pair Λ z e f, Cleared Λ z (2*h*time s₀ n₀ M ℓ) y.forward y.back ∧
      route (Local.links (Local.coeff o' (π z)) d n₀ M) (model o' c) (model o' b) =
      some ((w.down y).matrix b c,(w.down y).flip.matrix c b) := by
  have q := (w.down x).iso u.toData v.toData p.integral p.central
  have y := (Local.cleared (p.captured v.toData) l j).mp q
  rw [← eq] at y
  obtain ⟨⟨P,Q⟩,r⟩ := Routes.complete (Local.trail y)
  have a₀ : L ≤ M := by rw [eq];unfold Local.total Local.width Local.envelope;omega
  obtain ⟨a,rfl,rfl,p'⟩ := routed u v p.integral p.central hm t (Local.vertex a₀ l) r
  obtain ⟨z,v',_,q⟩ := w.lift O W a p'
  have a' : w.down z = a := Pair.ext v'
  exact ⟨z,q,by rw [a'];exact r⟩

omit [Algebra ℚ E] [Algebra ℚ F] in
theorem Pair.exists_adjustment (O : Object Λ z e) (p q : Pair Λ z e f) :
    ∃ v : Loop O, p.adjust v = q := by
  refine ⟨⟨q.join O.central p.flip⟩,Pair.ext ?_⟩
  change q.forward*p.back*p.forward = q.forward
  rw [mul_assoc,p.right,q.src.dst]

end WilliamsSSE.Paper.Corner
end
