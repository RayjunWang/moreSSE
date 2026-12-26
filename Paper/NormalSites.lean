import Paper.NormalProtected

/-!
# Simultaneous disjoint choice for every requested orbit
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open Williams.PositiveDelay Williams.Components Bridge
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

variable {p : Parameters t q m N l j h ν R₀ ρ}
  {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U} {Y : Equipped X p.c}

abbrev Requested (A : Matrix (Fin m) (Fin m) ℕ) (N k : ℕ) :=
  Σ i : Fin k, Protected A N i

def duration (x : Requested A N k) := x.1.val+1

theorem Together.sites (d : Together T A B p Y) :
    ∃ f : Requested A N (2^p.T) ↪ Stations X.L,
      ∀ a, markedList (2^p.T) X.x.D Y.i (f a) = Polynomial.X^(duration a) := by
  choose f inj label using d.one_degree
  refine ⟨⟨fun x => f x.1 x.2,?_⟩,fun x => label _ _⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change f i x = f j y at h
  have r := congrArg (markedList (2^p.T) X.x.D Y.i) h
  rw [label,label] at r
  have t := congrArg Polynomial.natDegree r
  rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X_pow] at t
  have e := Fin.ext (Nat.succ.inj t)
  subst j
  have k := inj i h
  rw [k]

end WilliamsSSE.Paper.Normalization
end
