import Paper.DeliveryUnion

/-! # A seed and generating set with readable delayed forward coordinates -/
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
open Corner (Pair Object Reduction Cleared)
open WilliamsSSE.Order (part)
variable {j k N M h H : X → ℕ}
  {L : ∀ x, Fin (t x) → E x}
  {c : ∀ x, Basis (Fin (n x)) ℚ (part (π x (e x)))}
  {l : ∀ x, Basis (Fin (n x)) ℚ (part (π x (f x)))}
  {g : ∀ x, Pair (Λ x) (z x) (e x) (f x)}
open Corner (Loop)
variable {O : ∀ x, Object (Λ x) (z x) (e x)}
  {I : ∀ x, Ideal (E x)} {d B C r' m : X → ℕ}

theorem Passage.present [∀ x, (I x).IsTwoSided]
    (u : Passage Γ Λ Ω π z h o b L)
    (O : ∀ x, Object (Λ x) (z x) (e x)) (W : ∀ x, Object (Λ x) (z x) (f x))
    (q : ∀ x, Corner.Input (Ω x) (π x (z x)) (b x) (d x) (r' x))
    (p : BasisData Γ Ω b (fun x => π x (e x)) c N)
    (p' : BasisData Γ Ω b (fun x => π x (f x)) l N)
    (v : GraphWidth Γ t n M d)
    (eq : ∀ x, M x=Local.total (n x) (Forms.limit (t x) (n x) (r' x)) (d x)
      (Forms.cap (n x) (N x)))
    (hm : ∀ x, Forms.Fits (M x) (a x)) (ht : ∀ x, Forms.Fits (d x) (a x))
    (m : ∀ x, Forms.ProductBound (o x) (r x))
    (ii : ∀ x i, i ∈ I x ↔ π x i=0) (nil : ∀ x, I x^h x=⊥)
    (g : ∀ x, Corner.Cover (Λ x) (o x) (H x) (I x))
    (be : ∀ x, Corner.limited (o x) (B x) (e x))
    (ye : Coordinates Γ o e) (yf : Coordinates Γ o f)
    (sk : Small Γ.size (fun x => 2*h x*Corner.time (t x) (n x) (M x) (a x)))
    (sb : Small Γ.size (fun x => Corner.cap (s x) (r x) (B x) (H x) (h x)))
    (y : ∀ x, Pair (Λ x) (z x) (e x) (f x)) :
    ∃ T : ∀ x, Set (Loop (O x)), ∃ k, Supply Γ o k T ∧
      ∃ w : ∀ x, Pair (Λ x) (z x) (e x) (f x),
        (∀ x, Cleared (Λ x) (z x) (k x) (w x).forward (w x).back) ∧
        Coordinates Γ o (fun x => z x^k x*(w x).forward) := by
  choose T a₀ c₀ y₀ using fun x =>
    pick_set (u.reduction x) (O x) (u.finish.integral x) (u.lifts x) (u.equations x)
      (q x) (p.basis x) (eq x) (hm x) (ht x) (u.start.integral x) (m x)
      (ii x) (nil x) (g x) (be x)
  choose w i j l' using fun x =>
    pick_seed (u.reduction x) (O x) (W x) (u.finish.integral x) (u.lifts x) (u.equations x)
      (q x) (p.basis x) (p'.basis x) (eq x) (hm x) (ht x) (y x)
  let k := fun x => Corner.time (t x) (n x) (M x) (a x)
  have b₀ (x) : k x ≤ 2*h x*k x := sizeTime_le (u.reduction x).pos _
  refine ⟨T,_,u.supply (I:=I) p v ye sk b₀ sb T a₀ c₀ y₀,w,i,
    u.read p p' ye yf sk b₀ j ?_⟩
  simp_rw [l']
  exact v.paths.1

end WilliamsSSE.Paper.Machine
end
