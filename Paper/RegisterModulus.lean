import Paper.RegisterContributions
import Paper.Counters

/-! # Computing a common modulus for all sign-gyration coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}
open Williams.StationaryTriangles WilliamsSSE.LocalTest Counting
variable {P : ∀ x, Rect (m x) (n x)} {Q : ∀ x, Rect (n x) (m x)}

theorem Can.factorial (p : Can Γ N) (r : Short Γ N) :
    Can Γ (fun x => (N x).factorial) := by
  apply p.fold (u:=fun _ i => i.factorial) (.lit 1)
  · exact ⟨_, (r.mul r).bound,fun x i h =>
      (Nat.factorial_le h.le).trans (Counting.factorial _)⟩
  intro Y Δ v i t _ k
  exact ((t.add (.lit 1)).mul k).congr fun _ => (Nat.factorial_succ _).symm

theorem Can.modulus (p : Can Γ N) (r : Short Γ N) :
    Can Γ (fun x => Counting.index (N x)+1) :=
  ((p.factorial r).power (((Can.lit 4).mul p).add (.lit 1))
    (((Short.const 4).mul r).add (.const 1))).congr fun _ => (Counting.modulus _).symm

theorem Can.recordWidth (p : Can Γ N) (r : Short Γ N) :
    Can Γ (fun x => 2^bits (N x)) :=
  (Can.lit 2).power ((p.mul p).mul (((Can.lit 4).mul p).add (.lit 1)))
    ((r.mul r).mul (((Short.const 4).mul r).add (.const 1)))

theorem Entries.reduce {i : ∀ x, Fin (m x)} {j : ∀ x, Fin (n x)}
    (h : Entries Γ P) (p : Can Γ (fun x => a x+1)) (c : Index Γ i) (u : Index Γ j) :
    Read Γ (fun x => LocalTest.reduce (a x) (P x) (i x) (j x)) := by
  refine ((h.get c u).mod (.natural p.read)).pos.congr fun x => ?_
  change (P x (i x) (j x) % (↑(a x+1 : ℕ):ℤ)).toNat =
    ((P x (i x) (j x) : ℤ) : ZMod (a x+1)).val
  rw [← ZMod.val_intCast,Int.toNat_natCast]

theorem Read.bounded (p : Read Γ f) (q : Can Γ g) (b : ∀ x, f x ≤ g x) :
    Can Γ f := by
  apply Can.supplied b q
  intro Y Δ v i k _
  exact (p.pull v).eq k.read

end WilliamsSSE.Paper.Machine
end
