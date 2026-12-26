import Paper.RegisterRectangles

/-! # Uniformly numbering maps between finite sets -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}

structure Numbers (I : Type) where
  size : ℕ
  key : I ≃ Fin size

namespace Numbers

def fin (k : ℕ) : Numbers (Fin k) := ⟨k,Equiv.refl _⟩

def pair {A B : Type} (a : Numbers A) (b : Numbers B) : Numbers (A × B) :=
  ⟨a.size*b.size,(a.key.prodCongr b.key).trans finProdFinEquiv⟩

def sum {A B : Type} (a : Numbers A) (b : Numbers B) : Numbers (A ⊕ B) :=
  ⟨a.size+b.size,(a.key.sumCongr b.key).trans finSumFinEquiv⟩

def address (a b : ℕ) : (Fin a → Fin b) ≃ Fin (b^a) := by
  apply Equiv.ofBijective (Address.label b a)
  apply (Fintype.bijective_iff_injective_and_card ..).mpr
  refine ⟨?_,by simp⟩
  intro f g e
  funext i
  apply Fin.ext
  rw [← Address.read f i,← Address.read g i]
  exact congrArg (fun x : Fin (b^a) => Address.digit b i x) e

def maps {A B : Type} (a : Numbers A) (b : Numbers B) : Numbers (A → B) :=
  ⟨b.size^a.size,(Equiv.arrowCongr a.key b.key).trans (address _ _)⟩

theorem read {A B : Type} (a : Numbers A) (b : Numbers B) (f : A → B) (i : A) :
    Address.digit b.size (a.key i) ((a.maps b).key f) = (b.key (f i)).val := by
  change Address.digit _ _ (Address.pack b.size a.size ((Equiv.arrowCongr a.key b.key) f)) = _
  rw [Address.read]
  simp

end Numbers

def Named (Γ : View X) (A : ∀ x, Numbers (I x)) (u : ∀ x, I x) :=
  Can Γ (fun x => ((A x).key (u x)).val)

variable {A : ∀ x, Numbers (I x)} {B : ∀ x, Numbers (J x)}
  {u v : ∀ x, I x}

theorem Named.can (p : Named Γ A u) :
    Can Γ (fun x => ((A x).key (u x)).val) := p

theorem Named.pull (p : Named Γ A u) (w : Query Δ Γ) :
    Named Δ (fun y => A (w y)) (fun y => u (w y)) := p.can.pull w

theorem Named.eq (p : Named Γ A u) (q : Named Γ A v) :
    Test Γ fun x => u x=v x :=
  (p.can.eq q.can).congr fun x => Fin.ext_iff.symm.trans (A x).key.injective.eq_iff

theorem Named.call {φ : ∀ x, I x → J x}
    (h : Named Γ (fun x => (A x).maps (B x)) φ)
    (r : Short Γ (fun x => (A x).size)) (s : Can Γ fun x => (B x).size)
    (p : Named Γ A u) : Named Γ B (fun x => φ x (u x)) :=
  (s.decompose p.can (r.mono fun _ => Fin.isLt _ |>.le) h.can).congr
    fun _ => Numbers.read ..

end WilliamsSSE.Paper.Machine
end
