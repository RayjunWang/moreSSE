import Paper.RegisterCombine

/-! # Computing the common combination on an arbitrary column -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}
variable {J : X → Type} {φ : ∀ x, J x → ℤ} {a₀ : ∀ x, J x}
variable [∀ x, Fintype (J x)] {B : ∀ x, Catalogue (J x)} {ψ : ∀ x, J x → ℤ}

theorem Listed.terms (h : Listed Γ B φ) (g : Read Γ fun x => divisor (φ x))
    (w : ∀ x, Distinguished (φ x) (a x) (a₀ x))
    (o : Read Γ fun x => a x/divisor (φ x)) (t : Can Γ p)
    (e : ∀ x, p x ∈ (a x/divisor (φ x)).primeFactors) :
    Signed Γ (fun x => (B x).reduced (φ x) (p x)) ∧
    Signed Γ (fun x => coefficient (a x/divisor (φ x))
      (lifted (a x/divisor (φ x)) ((B x).reduced (φ x))) (p x)) := by
  have k : Signed Γ (fun x => (B x).reduced (φ x) (p x)) :=
    (h.pick h g w t e).div (Signed.natural g)
  exact ⟨k,t.weight (Z₀:=fun x => (B x).reduced (φ x)) o k e
    (fun x => ((B x).chosen _ (w x) (e x)).2)⟩

theorem Listed.evaluate (h : Listed Γ B φ) (r : Listed Γ B ψ)
    (w : ∀ x, Distinguished (φ x) (a x) (a₀ x)) (o : Read Γ a)
    (p : Can Γ d) (v : ∀ x, Supported (a x) (d x))
    (t : Signed Γ fun x => ψ x (a₀ x)) :
    Signed Γ (fun x => (B x).evaluate (φ x) (a x) (a₀ x) (ψ x)) := by
  let M (x : X) := a x/divisor (φ x)
  let R (x : X) := (B x).reduced (φ x)
  let W (x : X) := coefficient (M x) (lifted (M x) (R x))
  have g := h.gcd o p v w
  have l : Read Γ M := o.div g
  have b (x) : Supported (M x) (d x) :=
    (v x).dvd (w x).nz ⟨_,(Nat.div_mul_cancel (w x).dvd).symm⟩
  have i : Signed Γ (fun x => total (M x) (lifted (M x) (R x)) (R x)) := by
    refine l.primeSum (f:=fun x j => W x j * R x j) p b ?_
    intro Y Δ u j c e
    have z := (h.pull u).terms (a:=fun y => a (u y)) (a₀:=fun y => a₀ (u y))
      (g.pull u) (fun _ => w _) (l.pull u) c e
    exact z.2.mul z.1
  have j : Signed Γ (fun x => ∑ j ∈ (M x).primeFactors, W x j * ψ x ((B x).pick (φ x) j)) := by
    refine l.primeSum (f:=fun x j => W x j * ψ x ((B x).pick (φ x) j)) p b ?_
    intro Y Δ u j c e
    have z := (h.pull u).terms (a:=fun y => a (u y)) (a₀:=fun y => a₀ (u y))
      (g.pull u) (fun _ => w _) (l.pull u) c e
    exact z.2.mul ((h.pull u).pick (a:=fun y => a (u y)) (a₀:=fun y => a₀ (u y))
      (r.pull u) (g.pull u) (fun _ => w _) c e)
  exact j.add ((((Signed.lit 1).sub i).div (Signed.natural l)).mul t)

end WilliamsSSE.Paper.Machine
end
