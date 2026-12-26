import Paper.DeliveryRead

/-! # A readable pair at a common signed lag -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K R : X → Type}
  [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)]
  [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]
  [∀ x, PartialOrder (R x)] [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
  {A : ∀ x, Matrix (J x) (J x) ℕ} {D : ∀ x, Matrix (K x) (K x) ℕ}
  {l : ∀ x, J x → R x} {r : ∀ x, K x → R x}
  {q k : X → ℕ}
  {U : ∀ x, Matrix (J x) (K x) ℤ} {V : ∀ x, Matrix (K x) (J x) ℤ}

def BothWays (Γ : View X) {J K R : X → Type}
    [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
    [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)] [∀ x, PartialOrder (R x)]
    (A : ∀ x, Matrix (J x) (J x) ℕ) (D : ∀ x, Matrix (K x) (K x) ℕ)
    (l : ∀ x, J x → R x) (r : ∀ x, K x → R x) (q : X → ℕ) :=
  ∃ k : X → ℕ, ∃ U : ∀ x, Matrix (J x) (K x) ℤ, ∃ V : ∀ x, Matrix (K x) (J x) ℤ,
    Small Γ.size k ∧ Stored Γ U ∧ Stored Γ V ∧
      (∀ x, Linear.Pair (A x) (D x) (l x) (r x) (q x) (U x) (V x) (k x)) ∧
      ∀ x, Linear.Lifts (A x) (D x) (U x)

omit [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] in
theorem bothWays (j : Few Γ J) (d : Few Γ K) (t : Small Γ.size q) (s : Small Γ.size k)
    (a : Stored Γ fun x => ints (A x)) (b : Stored Γ fun x => ints (D x))
    (v : Stored Γ U)
    (h : ∀ x, Linear.Pair (A x) (D x) (l x) (r x) (q x) (U x) (V x) (k x))
    (p : ∀ x, Linear.Lifts (A x) (D x) (U x)) : BothWays Γ A D l r q := by
  have g := v.reverse (B:=V) j d
    ((a.pow (t.mul s) j).congr fun x => (h x).lag.first.symm)
    ((b.pow (t.mul s) d).congr fun x => (h x).lag.second.symm)
  refine ⟨_,_,_,s.add s,v,g,fun x => ?_,p⟩
  refine ⟨?_,(h x).along,((h x).across.mul (h x).along).mul (h x).across⟩
  rw [(h x).lag.second,Nat.mul_add]
  simpa only [pow_zero,Matrix.one_mul,zero_add] using (h x).lag.delay 0 (q x*k x)

end WilliamsSSE.Paper.Machine
end
