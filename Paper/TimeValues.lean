import Paper.TimeIterate

/-! # A polynomial-time representation of vectors of integers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open ShortLag (digits)
open Machine.Binary
open Finset
variable {m : X → ℕ} {u : ∀ x, Fin (m x) → ℤ} {r : X → ℤ}

def number (z : ℤ) := Nat.pair z.toNat (-z).toNat

theorem Signed.number (p : Signed Γ r) : Can Γ (fun x => Fast.number (r x)) :=
  p.pos.pair p.neg

theorem Signed.fromNumber (p : Can Γ fun x => Fast.number (r x)) : Signed Γ r :=
  ⟨p.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair ..),
   p.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair ..)⟩

def vector {k : ℕ} (z : Fin k → ℤ) := encode (fun i => number (z i)) 0

def Values (Γ : View X) {m : X → ℕ} (u : ∀ x, Fin (m x) → ℤ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (m (v y))},
    Index Δ i → Signed Δ (fun y => u (v y) (i y))

theorem Values.pull (p : Values Γ u) (v : Query Δ Γ) : Values Δ (fun y => u (v y)) := by
  intro Z Θ w i k
  exact p (v.comp w) k

theorem Values.get (p : Values Γ u) {i : ∀ x, Fin (m x)} (h : Index Γ i) :
    Signed Γ (fun x => u x (i x)) := p (Query.id Γ) h

theorem Values.build (p : Values Γ u) (t : Brief Γ m) : Can Γ (fun x => vector (u x)) := by
  apply t.encode (Can.lit 0)
  intro Y Δ v i h
  exact (p v h).number

theorem Values.decode (t : Brief Γ m) (p : Can Γ fun x => vector (u x)) : Values Γ u := by
  intro Y Δ v i h
  exact .fromNumber ((p.pull v).field (t.pull v) h)

theorem bounded_values (t : Tiny n m) (b : Small n a)
    (h : ∀ x i, (u x i).natAbs ≤ a x) : Small n (fun x => vector (u x)) := by
  have c : Small (fun z : Positions m => n z.1) (fun z => number (u z.1 z.2)) := by
    have r := b.after (fun z : Positions m => z.1)
    exact (r.mono (f:=fun z => (u z.1 z.2).toNat) (fun z => by have := h z.1 z.2;omega)).pair
      (r.mono (f:=fun z => (-u z.1 z.2).toNat) (fun z => by have := h z.1 z.2;omega))
  obtain ⟨g,w,e⟩ := tiny_envelope (u:=fun x i => number (u x i)) c
  exact small_encode t w (.const 0) e

end WilliamsSSE.Paper.Fast
end
