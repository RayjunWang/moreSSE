import Paper.RegisterCatalogue

/-! # Choosing the first minor whose normalized value is a unit at a prime -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}
variable {J : X → Type} {φ : ∀ x, J x → ℤ} {a₀ : ∀ x, J x}

namespace Catalogue
variable {I : Type} [Fintype I] (C : Catalogue I) (f : I → ℤ)
    {A p : ℕ} {a : I}

def usable (p i : ℕ) := decide (¬ (p:ℤ) ∣ f (C.read i)/divisor f)

def slot (p : ℕ) := ((List.range C.size).find? (C.usable f p)).getD 0

def pick (p : ℕ) := C.read (C.slot f p)

def reduced (p : ℕ) := f (C.pick f p)/divisor f

theorem available (h : Distinguished f A a) (e : p ∈ (A/divisor f).primeFactors) :
    ∃ i < C.size, C.usable f p i := by
  have : Nonempty I := ⟨a⟩
  obtain ⟨u,s⟩ := exists_selection f A
  obtain ⟨i,r,t⟩ := C.all (u p)
  exact ⟨i,r,by rw [usable,t]; exact decide_eq_true (selected h e (s p))⟩

theorem chosen (h : Distinguished f A a) (e : p ∈ (A/divisor f).primeFactors) :
    C.slot f p<C.size ∧ ¬ (p:ℤ) ∣ C.reduced f p := by
  obtain ⟨i,r,t⟩ := C.available f h e
  have q : (List.range C.size).find? (C.usable f p) ≠ none := by
    intro v
    have := List.find?_range_eq_none.mp v i r
    simp [t] at this
  obtain ⟨j,s⟩ := Option.ne_none_iff_exists'.mp q
  have w := List.find?_range_eq_some.mp s
  rw [reduced,pick,slot,s]
  exact ⟨List.mem_range.mp w.2.1,of_decide_eq_true w.1⟩

end Catalogue

variable [∀ x, Fintype (J x)] {B : ∀ x, Catalogue (J x)}

theorem Listed.slot (h : Listed Γ B φ) (g : Read Γ fun x => divisor (φ x))
    (w : ∀ x, Distinguished (φ x) (a x) (a₀ x)) (t : Can Γ p)
    (e : ∀ x, p x ∈ (a x/divisor (φ x)).primeFactors) :
    Can Γ (fun x => (B x).slot (φ x) (p x)) := by
  refine h.size.first (S:=fun x => (B x).usable (φ x) (p x))
    ?_ fun x => (B x).available _ (w x) (e x)
  intro Y Δ v i q d
  have z := (h.value v q d).div (Signed.natural (g.pull v))
  exact ((Signed.natural (t.pull v).read).dvd z).not.congr fun _ => decide_eq_true_iff.symm

theorem Listed.pick {ψ : ∀ x, J x → ℤ} (h : Listed Γ B φ) (r : Listed Γ B ψ)
    (g : Read Γ fun x => divisor (φ x)) (w : ∀ x, Distinguished (φ x) (a x) (a₀ x))
    (t : Can Γ p) (e : ∀ x, p x ∈ (a x/divisor (φ x)).primeFactors) :
    Signed Γ (fun x => ψ x ((B x).pick (φ x) (p x))) :=
  r.value (Query.id Γ) (h.slot g w t e) (fun x => ((B x).chosen _ (w x) (e x)).1)

end WilliamsSSE.Paper.Machine
end
