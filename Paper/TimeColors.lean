import Paper.TimeClearing
import Paper.RegisterSigns

/-! # Polynomial-time access to sign-gyration vectors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}

def Colors (Γ : View X) {N : X → ℕ} (F : ∀ x, SG.Vector (N x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (N (v y))},
    Index Δ i → Can Δ fun y => (F (v y) (i y)).val

namespace Colors

theorem pull (p : Colors Γ F) (v : Query Δ Γ) : Colors Δ (fun y => F (v y)) := by
  intro Z Θ w i t
  exact p (v.comp w) t

theorem get (p : Colors Γ F) {i : ∀ x, Fin (N x)} (h : Index Γ i) :
    Can Γ (fun x => (F x (i x)).val) := p (Query.id Γ) h

theorem congr (p : Colors Γ F) (e : ∀ x, F x=H x) : Colors Γ H := funext e ▸ p

theorem zero : Colors Γ (fun x => (0:SG.Vector (N x))) := by
  intro Y Δ v i t
  exact .lit 0

theorem add (p : Colors Γ F) (q : Colors Γ H) :
    Colors Γ fun x => F x+H x := by
  intro Y Δ v i t
  exact ((p v t).add (q v t)).mod (t.can.add (.lit 1))

theorem neg (p : Colors Γ F) : Colors Γ fun x => -F x := by
  intro Y Δ v i t
  have b := t.can.add (.lit 1)
  exact (b.sub (p v t)).mod b

theorem ite (s : Test Γ S) [DecidablePred S] (p : Colors Γ F) (q : Colors Γ H) :
    Colors Γ fun x => if S x then F x else H x := by
  intro Y Δ v i t
  refine ((s.pull v).ite (p v t) (q v t)).congr fun y => ?_
  simp only
  split <;> rfl

theorem branch (s : Test Γ S) (p : Colors (Γ.sub S) fun z => F z)
    (q : Colors (Γ.sub fun z => ¬ S z) fun z => F z) : Colors Γ F := by
  intro Y Δ v i t
  apply (s.pull v).branch
  · let w := Query.incl Δ fun y => S (v y)
    exact p (v.restrict S) (t.pull w)
  · let w := Query.incl Δ fun y => ¬ S (v y)
    exact q (v.restrict (fun x => ¬S x)) (t.pull w)


theorem sub (p : Colors Γ F) (q : Colors Γ H) : Colors Γ fun x => F x-H x :=
  (p.add q.neg).congr fun _ => (sub_eq_add_neg ..).symm

open scoped Fin.CommRing Fin.NatCast

theorem scale (p : Colors Γ F) (b : Can Γ a) : Colors Γ fun x => a x • F x := by
  intro Y Δ v i t
  have z := t.can.add (.lit 1)
  refine ((((b.pull v).mod z).mul (p v t)).mod z).congr fun y => ?_
  simp only [Pi.smul_apply,nsmul_eq_mul,Fin.val_mul,Fin.val_natCast]

theorem signed (p : Colors Γ F) {z : X → ℤ} (b : Signed Γ z) :
    Colors Γ fun x => z x • F x := by
  refine ((p.scale b.pos).sub (p.scale b.neg)).congr fun x => ?_
  have a : z x = ((z x).toNat : ℤ) - ((-z x).toNat : ℤ) := by omega
  exact (by conv => rhs; rw [a,sub_smul,natCast_zsmul,natCast_zsmul])

end Colors

end WilliamsSSE.Paper.Fast
end
