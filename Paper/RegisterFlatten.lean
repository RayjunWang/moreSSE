import Paper.RegisterLabels

/-! # Recovering coordinates from mixed radix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}

variable {A : ∀ x, Numbers (I x)} {B : ∀ x, Numbers (J x)}
  {u : ∀ x, I x × J x}

theorem Named.split (p : Named Γ (fun x => (A x).pair (B x)) u)
    (q : Can Γ fun x => (B x).size) :
    Named Γ A (fun x => (u x).1) ∧ Named Γ B (fun x => (u x).2) := by
  have e (x) := finProdFinEquiv.symm_apply_apply
    ((A x).key (u x).1,(B x).key (u x).2)
  exact ⟨(p.can.div q).congr fun x => congrArg (fun z => z.1.val) (e x),
    (p.can.mod q).congr fun x => congrArg (fun z => z.2.val) (e x)⟩

theorem Named.merge (h : Named Γ A (fun x => (u x).1))
    (p : Named Γ B (fun x => (u x).2)) (q : Can Γ fun x => (B x).size) :
    Named Γ (fun x => (A x).pair (B x)) u :=
  p.can.add (q.mul h.can)

theorem Can.sumNames [∀ x, Fintype (I x)] {t : ∀ x, I x → ℕ}
    (p : Can Γ fun x => (A x).size)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {i : ∀ y, I (w y)},
      Named Δ (fun y => A (w y)) i → Can Δ (fun y => t (w y) (i y))) :
    Can Γ (fun x => ∑ i, t x i) := by
  refine (p.sumFin (u:=fun x j => t x ((A x).key.symm j)) ?_).congr
    fun x => (A x).key.symm.sum_comp (t x)
  intro Y Δ v i k
  refine h v (i:=fun y => (A (v y)).key.symm (i y)) ?_
  exact k.can.congr fun y => congrArg Fin.val ((A (v y)).key.apply_symm_apply _).symm

theorem Can.allNames {t : ∀ x, I x → Prop}
    (p : Can Γ fun x => (A x).size)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {i : ∀ y, I (w y)},
      Named Δ (fun y => A (w y)) i → Test Δ (fun y => t (w y) (i y))) :
    Test Γ (fun x => ∀ i, t x i) := by
  refine (p.allFin (S:=fun x j => t x ((A x).key.symm j)) ?_).congr
    fun x => (A x).key.symm.surjective.forall.symm
  intro Y Δ v i k
  refine h v (i:=fun y => (A (v y)).key.symm (i y)) ?_
  exact k.can.congr fun y => congrArg Fin.val ((A (v y)).key.apply_symm_apply _).symm

theorem Index.add [∀ x, NeZero (n x)] {i j : ∀ x, Fin (n x)} (p : Index Γ i)
    (q : Index Γ j) (r : Can Γ n) : Index Γ (fun x => i x+j x) :=
  (p.can.add q.can).mod r

theorem Index.minus [∀ x, NeZero (n x)] {i : ∀ x, Fin (n x)} (p : Index Γ i)
    (r : Can Γ n) : Index Γ (fun x => -i x) :=
  (r.sub p.can).mod r

theorem Index.one [∀ x, NeZero (n x)] (r : Can Γ n) :
    Index Γ (fun x => (1:Fin (n x))) := (Can.lit 1).mod r

theorem Index.zero [∀ x, NeZero (n x)] : Index Γ (fun x => (0:Fin (n x))) := Can.lit 0

end WilliamsSSE.Paper.Machine
end
