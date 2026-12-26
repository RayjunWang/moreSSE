import Paper.RegisterShort
import Paper.AddressDigits

/-! # A counter for arbitrary column selections -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {d m k r : X → ℕ}

def columns (k : ℕ) {s : ℕ} (p : 0<s) : Catalogue (Fin k → Fin s) where
  size := s^k
  read i j := ⟨Address.digit s j.val i,Address.bound _ _ p⟩
  all v := ⟨Address.pack s k v,Address.limit _,funext fun j => Fin.ext (Address.read v j)⟩

theorem Can.decompose (p : Can Γ m) (v : Can Γ k) (h : Short Γ k) (t : Can Γ a) :
    Can Γ (fun x => Address.digit (m x) (k x) (a x)) :=
  ((t.div (p.power v h)).mod p).congr fun _ => (Address.quotient ..).symm

def PositionsOf (Γ : View X) {m k : X → ℕ} (v : ∀ x, Fin (k x) → Fin (m x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (w : Query Δ Γ) {i : ∀ y, Fin (k (w y))},
    Index Δ i → Index Δ (fun y => v (w y) (i y))

theorem PositionsOf.pull {v : ∀ x, Fin (k x) → Fin (m x)}
    (p : PositionsOf Γ v) (w : Query Δ Γ) :
    PositionsOf Δ (fun y => v (w y)) := by
  intro Z Θ q i j
  exact p (w.comp q) j

theorem chosen_columns (p : Can Γ m) (r : ∀ x, 0<m x) (e : Short Γ k)
    (t : Can Γ a) :
    PositionsOf Γ (fun x => (columns (k x) (r x)).read (a x)) := by
  intro Y Δ v i z
  exact (p.pull v).decompose z.can ((e.pull v).mono fun y => (i y).isLt.le) (t.pull v)

theorem Entries.submatrix {A : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
    {u : ∀ x, Fin (k x) → Fin (n x)} {v : ∀ x, Fin (r x) → Fin (m x)}
    (p : Entries Γ A) (e : PositionsOf Γ u) (h : PositionsOf Γ v) :
    Entries Γ (fun x => (A x).submatrix (u x) (v x)) := by
  intro Y Δ w i j s t
  exact p w (e w s) (h w t)

theorem PositionsOf.ids : PositionsOf Γ (fun x => @id (Fin (n x))) := by
  intro Y Δ v i t
  exact t
theorem PositionsOf.cast (r : ∀ x, k x≤m x) :
    PositionsOf Γ (fun x => Fin.castLE (r x)) := by
  intro Y Δ w i t
  exact t

end WilliamsSSE.Paper.Machine
end
