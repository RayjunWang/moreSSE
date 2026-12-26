import Paper.RouteCost
import Mathlib.SetTheory.Cardinal.Finite

/-! # Short quotient paths retaining an arbitrary finite collection of characters -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Routes
variable {V M : Type} {x y z : V} {a b c d : M} {n : ℕ}
variable {g : List (Link V M)} {e : Link V M}

variable [Monoid M] {m k : ℕ} {G C : Type} [Group G] [Group C]
  {π : G →* M} {σ : G →* C} {u v : G}

open Relation

theorem descend {T : Set M} (l : ∀ a ∈ T, ∃ u, π u = a ∧ Cost g x k a)
    (σ : G →* C) (h : a ∈ Submonoid.closure T) :
    ∃ u, π u = a ∧ ∀ z, ReflTransGen (shift g x k π σ) z (z * σ u) := by
  induction h using Submonoid.closure_induction with
  | mem a m =>
    obtain ⟨u,rfl,p⟩ := l _ m
    exact ⟨u,rfl,fun _ => .single ⟨u,p,rfl⟩⟩
  | one => exact ⟨1,map_one _,fun z => by rw [map_one,mul_one]⟩
  | mul a b _ _ i j =>
    obtain ⟨u,rfl,s⟩ := i
    obtain ⟨v,rfl,t⟩ := j
    refine ⟨u*v,map_mul ..,fun z => ?_⟩
    rw [map_mul,← mul_assoc]
    exact (s z).trans (t _)

theorem compress [Finite C] {T : Set M} (l : ∀ a ∈ T, ∃ u, π u = a ∧ Cost g x k a)
    (σ : G →* C) (h : π u ∈ Submonoid.closure T) :
    ∃ v, Cost g x (Nat.card C*k) (π v) ∧ σ v = σ u := by
  obtain ⟨v,p,t⟩ := descend l σ h
  have z := t 1
  rw [one_mul] at z
  have d : π (v⁻¹*u) = 1 := by rw [map_mul,← p,← map_mul,inv_mul_cancel,map_one]
  have s : ReflTransGen (shift g x k π σ) 1 (σ u) :=
    z.tail ⟨v⁻¹*u,by rw [d];exact .one ..,by rw [← map_mul,mul_inv_cancel_left]⟩
  let _ := Fintype.ofFinite C
  exact lift_walk ((Search.finite _ (by rw [Nat.card_eq_fintype_card];omega)).mp s)

variable [DecidableEq V]

theorem compressed [Finite C] (l : TwoWay g) (h : ∀ a ∈ generators g x, ∃ v, π v=a)
    (σ : G →* C) (p : ∃ b, Trail g x x (π u) b) :
    ∃ v, Cost g x (Nat.card C*(2*(vertices g x).card+1)) (π v) ∧ σ v = σ u := by
  have q : π u ∈ generated g x := by rw [span l];exact p
  exact compress (T:={a | a ∈ generators g x})
    (fun a t => ⟨_,(h a t).choose_spec,closed l t⟩) σ q

end WilliamsSSE.Paper.Routes
