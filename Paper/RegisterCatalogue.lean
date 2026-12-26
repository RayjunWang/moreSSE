import Paper.RegisterDivisor

/-! # Finite lists of minors with repeated entries allowed -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}
variable {J : X → Type} {φ : ∀ x, J x → ℤ} {a₀ : ∀ x, J x}

structure Catalogue (I : Type) where
  size : ℕ
  read : ℕ → I
  all : ∀ v, ∃ i<size, read i=v

variable {B : ∀ x, Catalogue (J x)}

structure Listed (Γ : View X) (B : ∀ x, Catalogue (J x)) (φ : ∀ x, J x → ℤ) : Prop where
  size : Can Γ (fun x => (B x).size)
  value : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ}, Can Δ i →
    (∀ y, i y < (B (v y)).size) → Signed Δ fun y => φ (v y) ((B (v y)).read (i y))

theorem Listed.pull (h : Listed Γ B φ) (w : Query Δ Γ) :
    Listed Δ (fun y => B (w y)) (fun y => φ (w y)) :=
  ⟨h.size.pull w,fun v _ r e => h.value (w.comp v) r e⟩

variable [∀ x, Fintype (J x)]

theorem Listed.gcd (h : Listed Γ B φ) (r : Read Γ a) (p : Can Γ d)
    (v : ∀ x, Supported (a x) (d x)) (w : ∀ x, Distinguished (φ x) (a x) (a₀ x)) :
    Read Γ (fun x => divisor (φ x)) := by
  refine r.fromPowers p v (fun x => (w x).nz) (fun x => (w x).dvd) ?_
  intro Y Δ u z k
  let S y i := z y ∣ (φ (u y) ((B (u y)).read i)).natAbs
  have t : Inspect Δ (fun y => (B (u y)).size) S := by
    intro Z Θ q i c l
    exact (k.pull q).dvd (h.value (u.comp q) c l).abs
  refine ((h.size.pull u).all_lt (S:=S) (fun v _ r e => t v r e)).congr ?_
  intro y
  constructor
  · intro g
    apply Finset.dvd_gcd
    intro i _
    obtain ⟨j,l,rfl⟩ := (B (u y)).all i
    exact g j l
  · intro g i _
    exact g.trans (Int.natCast_dvd.mp (MinorWeights.divides _ _))

end WilliamsSSE.Paper.Machine
end
