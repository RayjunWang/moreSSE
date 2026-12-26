import Paper.RegisterListDelay

/-! # Uniform certified access to monoid generators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
  {s t r : X → ℕ} {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {b : ∀ x, Basis (Fin (t x)) ℚ (F x)}
  {z w e f : ∀ x, E x} {Λ : ∀ x, Subring (E x)} {Ω : ∀ x, Subring (F x)}
  {π : ∀ x, E x →+* F x}
open MulOpposite
open Corner (Object Loop Pair Cleared)
open Comparison (evaluate)
variable {O : ∀ x, Object (Λ x) (z x) (e x)} {T : ∀ x, Set (Loop (O x))}
  {k B : X → ℕ} {u : ∀ x, List (Loop (O x) × ℕ)}
  {g : ∀ x, Pair (Λ x) (z x) (e x) (f x)}

structure Supply (Γ : View X) {E : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
    {s : X → ℕ} {Λ : ∀ x, Subring (E x)} {z e : ∀ x, E x} {O : ∀ x, Object (Λ x) (z x) (e x)}
    (o : ∀ x, Basis (Fin (s x)) ℚ (E x)) (k : X → ℕ) (T : ∀ x, Set (Loop (O x))) : Prop where
  generates : ∀ x, Corner.All (T x)
  scale : Small Γ.size k
  clear : ∀ x, ∀ v ∈ T x, Cleared (Λ x) (z x) (k x) v.val.forward v.val.back
  read : ∀ {Y : Type} (r : Y → X) (v : ∀ y, Loop (O (r y))), (∀ y, v y ∈ T (r y)) →
    Coordinates (Γ.after r) (fun y => o (r y))
      (fun y => z (r y)^k (r y) * (v y).val.forward)

theorem Supply.product (d : OrderData Γ Λ o) (p : Supply Γ o k T)
    (c : Coordinates Γ o e)
    (b : Short Γ B) (h : ∀ x, (u x).length ≤ B x)
    (l : ∀ x, ∀ a ∈ u x, a.1 ∈ T x ∧ a.2 < 2^B x) :
    Coordinates Γ o (fun x => z x^(k x*stepTotal (u x)) * (evaluate (u x)).val.forward) := by
  let r : Positions (fun x => (u x).length) → X := Sigma.fst
  let a := fun y : Positions (fun x => (u x).length) => (u y.1).get y.2
  have t (y) := l (r y) (a y) (List.get_mem ..)
  have v := p.read r (fun y => (a y).1) (fun y => (t y).1)
  have s : Small (Γ.after r).size (fun y => (a y).2) :=
    (b.after r).bound.mono fun y => (t y).2.le
  have q := ((d.after r).action v (fun y => (p.clear _ _ (t y).1).1)).pow s (d.size.after r)
  have i := Action.prod (W:=fun x => token (O:=O x) (k x)) (u:=u) d.size (b.mono h) q
  exact (i.run c d.size).congr fun _ => collect _ _

theorem steps_le {D : Type} [Ring D] {Λ : Subring D} {z e : D} {O : Object Λ z e}
    {l : List (Loop O × ℕ)} {c : ℕ} (h : ∀ a ∈ l, a.2<c) :
    stepTotal l ≤ l.length*c := by
  induction l with
  | nil => simp [stepTotal]
  | cons a l ih =>
    rw [List.length_cons,Nat.succ_mul,show stepTotal (a::l)=stepTotal l+a.2 by simp [stepTotal,add_comm]]
    exact Nat.add_le_add (ih fun u t => h u (List.mem_cons_of_mem _ t)) (h a List.mem_cons_self).le

end WilliamsSSE.Paper.Machine
end
