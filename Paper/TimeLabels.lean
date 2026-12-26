import Paper.TimeAdj

/-! # An explicit numbering for auxiliary finite sets -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset
variable {I J : X → Type}

structure Labels (Γ : View X) (I : X → Type) where
  count : X → ℕ
  length : Brief Γ count
  enum : ∀ x, I x ≃ Fin (count x)

namespace Labels

def pull (D : Labels Γ I) (v : Query Δ Γ) : Labels Δ (fun y => I (v y)) :=
  ⟨_,D.length.pull v,fun y => D.enum (v y)⟩

def standard (p : Brief Γ n) : Labels Γ (fun x => Fin (n x)) :=
  ⟨n,p,fun _ => Equiv.refl _⟩

theorem card (D : Labels Γ I) [∀ x, Fintype (I x)] :
    Brief Γ (fun x => Fintype.card (I x)) := by
  refine D.length.congr fun x => ?_
  rw [Fintype.card_congr (D.enum x),Fintype.card_fin]

end Labels

def Known (D : Labels Γ I) (i : ∀ x, I x) := Index Γ (fun x => D.enum x (i x))

variable {D : Labels Γ I} {i j : ∀ x, I x}

theorem Known.index (h : Known D i) : Index Γ (fun x => D.enum x (i x)) := h

theorem Known.pull (h : Known D i) (v : Query Δ Γ) :
    Known (D.pull v) (fun y => i (v y)) := h.index.pull v

theorem Known.eq (p : Known D i) (q : Known D j) :
    Test Γ (fun x => i x = j x) :=
  (p.index.eq q.index).congr fun x => (D.enum x).injective.eq_iff

theorem Labels.atIndex (D : Labels Γ I) {k : ∀ x, Fin (D.count x)} (p : Index Γ k) :
    Known D (fun x => (D.enum x).symm (k x)) := by
  unfold Known
  simpa only [Equiv.apply_symm_apply] using p

end WilliamsSSE.Paper.Fast
end
