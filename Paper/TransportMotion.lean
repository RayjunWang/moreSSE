import Paper.TransportRouted

/-! # Positive movements on one frame with recorded actions on the two sides -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]
variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}
variable {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
  {G : Matrix (Fin l) (Fin l) ℤ} {c₀ : Fin l → M} {z z' : SG.Vector N}

open Signed Williams.Components Williams.PositiveDelay Williams.Rounding Williams.Crossing
open Williams.Subdivision Williams.Action Williams.Rounding.Hub
open Filter WilliamsSSE.Delay
variable {E : Mat m m} {J : Mat d d}
variable {i j p q : Fin n} {L : Matrix (Fin n) (Fin n) Z} {x y : Z}

structure ActionPair (e : Fin n ↪ ℕ) (P Q : Matrix (Fin n) (Fin n) Z)
    (a b : Fin n → M) (l r : St (RingAt N)) extends Pair P Q a b where
  lhs : St Z
  rhs : St Z
  left_lift : Displays e lhs L
  right_lift : Displays e rhs D
  src : push (reduce N) lhs=l
  dst : push (reduce N) rhs=r

variable {l₁ l₂ r₁ r₂ : St (RingAt N)}

def ActionPair.join (f : ActionPair e P Q a b l₁ r₁)
    (g : ActionPair e Q D b c l₂ r₂) : ActionPair e P D a c (l₂*l₁) (r₂*r₁) where
  toPair := compose f.toPair g.toPair
  lhs := g.lhs*f.lhs
  rhs := g.rhs*f.rhs
  left_lift := g.left_lift.mul f.left_lift
  right_lift := g.right_lift.mul f.right_lift
  src := by rw [map_mul,g.src,f.src]
  dst := by rw [map_mul,g.dst,f.dst]

def ActionPair.step (f : ActionPair e P Q a b l₁ r₁)
    (t : l₁*U*r₁⁻¹=V) (h : 0 < N) : Arrow h e P Q a b U V 0 where
  toPair := f.toPair
  lhs := f.lhs
  rhs := f.rhs
  left_lift := f.left_lift
  right_lift := f.right_lift
  comparison := by rw [Character.comparison,f.src,f.dst,← t,encode_zero];simp;group

structure Motion (e : Fin n ↪ ℕ) (P Q : Matrix (Fin n) (Fin n) Z) (l r : St (RingAt N)) : Prop where
  run : ∀ {M : Type} [AddCommGroup M] [Module Z M] {m : ℕ} {E : Mat m m}
    {u : Fin m → M} {a : Fin n → M}, Access E u P a →
    ∃ b, Access E u Q b ∧ Nonempty (ActionPair e P Q a b l r)

theorem Motion.refl (N : ℕ) (e : Fin n ↪ ℕ) (P : Matrix (Fin n) (Fin n) Z) :
    Motion (N:=N) e P P 1 1 := by
  constructor
  intro M _ _ m E u a p
  exact ⟨_,p,⟨identity P a,1,1,Displays.one _,Displays.one _,map_one _,map_one _⟩⟩

theorem Motion.join (f : Motion e P Q l₁ r₁) (g : Motion e Q D l₂ r₂) :
    Motion e P D (l₂*l₁) (r₂*r₁) := by
  constructor
  intro M _ _ m E u a p
  obtain ⟨b,q,⟨v⟩⟩ := f.run p
  obtain ⟨c,z,⟨w⟩⟩ := g.run q
  exact ⟨_,z,⟨v.join w⟩⟩

end WilliamsSSE.Paper.Transport
end
