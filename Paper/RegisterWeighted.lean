import Paper.RegisterWalker
import Paper.AddressClock
import Paper.AddressUnique

/-! # Weighted sums on finite types with known codes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {A : ∀ x, Numbers (I x)} {u w : ∀ x, I x} {S : ∀ x, I x → Prop}

theorem Signed.sumNames [∀ x, Fintype (I x)] {f : ∀ x, I x → ℤ}
    (p : Can Γ fun x => (A x).size)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {i : ∀ y, I (w y)},
      Named Δ (fun y => A (w y)) i → Signed Δ (fun y => f (w y) (i y))) :
    Signed Γ (fun x => ∑ i, f x i) := by
  refine (Signed.sumFin (u:=fun x j => f x ((A x).key.symm j)) p ?_).congr
    fun x => (A x).key.symm.sum_comp (f x)
  intro Y Δ v i k
  refine h v (i:=fun y => (A (v y)).key.symm (i y)) ?_
  exact k.can.congr fun y => congrArg Fin.val ((A (v y)).key.apply_symm_apply _).symm

theorem Entries.sumNames [∀ x, Fintype (I x)]
    {f : ∀ x, I x → Matrix (Fin (m x)) (Fin (n x)) ℤ}
    (p : Can Γ fun x => (A x).size)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {i : ∀ y, I (w y)},
      Named Δ (fun y => A (w y)) i → Entries Δ (fun y => f (w y) (i y))) :
    Entries Γ (fun x => ∑ i, f x i) := by
  intro Y Δ v i j r t
  simp_rw [Matrix.sum_apply]
  apply Signed.sumNames (A:=fun y => A (v y)) (p.pull v)
  intro Z Θ w l a
  exact (h (v.comp w) a).get (r.pull w) (t.pull w)

theorem Entries.ite {B C : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
    {P : X → Prop} [DecidablePred P]
    (t : Test Γ P) (p : Entries Γ B) (q : Entries Γ C) :
    Entries Γ (fun x => if P x then B x else C x) := by
  intro Y Δ v i j r s
  refine (Signed.choose (t.pull v) (p v r s) (q v r s)).congr fun y => ?_
  dsimp only
  split <;> rfl

def Numbers.option (k : ℕ) : Numbers (Option (Fin k)) := ⟨k+1,(finSuccEquiv k).symm⟩

end WilliamsSSE.Paper.Machine
end
