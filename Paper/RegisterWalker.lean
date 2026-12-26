import Paper.RegisterPosition

/-! # Accessing individual vertices of an exponentially long path -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {A : ∀ x, Numbers (I x)} {u w : ∀ x, I x} {S : ∀ x, I x → Prop}
variable {g : ∀ x, I x → I x → Prop}
open Search

theorem Named.ite {P : X → Prop} [DecidablePred P]
    (t : Test Γ P) (p : Named Γ A u) (q : Named Γ A w) :
    Named Γ A (fun x => if P x then u x else w x) := by
  refine (t.ite p.can q.can).congr fun x => ?_
  dsimp only
  split <;> rfl

theorem Edges.follow (h : Edges Γ A g) (s : Can Γ fun x => (A x).size)
    (p : Can Γ m) (q : Named Γ A u) (b : Named Γ A w) :
    Named Γ A (fun x => Machine.follow (A x) (g x) (u x) (w x) (m x)) := by
  classical
  unfold Machine.follow
  apply Named.ite (q.eq b) q
  apply Named.select s q
  intro Y Δ v i a
  exact (((q.pull v).eq a).or (h v (q.pull v) a)).and
    ((h.pull v).path (s.pull v) (p.pull v) a (b.pull v))

theorem Edges.position (h : Edges Γ A g) (s : Can Γ fun x => (A x).size)
    (p : Can Γ m) (q : Named Γ A u) (b : Named Γ A w) (t : Can Γ k) :
    Named Γ A (fun x => Machine.position (A x) (g x) (u x) (w x) (m x) (k x)) := by
  let loc (x) := Machine.position (A x) (g x) (u x) (w x) (m x)
  apply t.fold (u:=fun x j => ((A x).key (loc x j)).val) q.can
    ⟨_,s.bound,fun _ _ _ => (Fin.isLt _).le⟩
  intro Y Δ v i a _ l
  have z : Named Δ (fun y => A (v y)) (fun y => loc (v y) (i y)) := l
  exact ((h.pull v).follow (s.pull v) ((p.pull v).sub (a.add (.lit 1))) z (b.pull v)).can

theorem Edges.reachable [∀ x, Fintype (I x)]
    (h : Edges Γ A g) (s : Can Γ fun x => (A x).size)
    (q : Named Γ A u) (b : Named Γ A w) :
    Test Γ fun x => Relation.ReflTransGen (g x) (u x) (w x) := by
  refine (h.path s s q b).congr fun x => (Search.finite _ ?_).symm
  rw [Fintype.card_congr (A x).key,Fintype.card_fin]
  omega

end WilliamsSSE.Paper.Machine
end
