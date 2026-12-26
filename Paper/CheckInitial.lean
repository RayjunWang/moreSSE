import Paper.CheckDischarge

/-! # The initial positive lag pair for a recurrent input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}

open Components (word_of_sse)

theorem start {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
    {q : ℕ} (t : 0<q) (a : Saturated (ints A ^ q)) (b : Saturated (ints B ^ q))
    (v : Subdivision.SSE A B) :
    ∃ (r : Fin n → Phases (ints A ^ q)) (U : Matrix (Fin m) (Fin n) ℤ)
      (V : Matrix (Fin n) (Fin m) ℤ) (k : ℕ), Linear.Frame B r q ∧
        Linear.Pair A B (phase (ints A ^ q)) r q U V k ∧ Good U ∧ Good V ∧ Linear.Lifts A B U := by
  obtain ⟨P,u⟩ := word_of_sse v
  obtain ⟨k,Q,z,_⟩ := Actions.inverse_word u
  obtain ⟨r,V,h,i,y⟩ := ShortLag.matching t a b z
  exact ⟨r,_,V,k,h,i,good_ints _,y,Linear.natural_iff.mpr (Actions.word u)⟩

theorem starts (a : Data Γ A η) (b : Data Γ B η)
    (ra : ∀ x, Components.Recurrent (A x)) (rb : ∀ x, Components.Recurrent (B x))
    (c : Can Γ l) (d : Short Γ l) (e : ∀ x, m x ≤ l x) (f : ∀ x, n x ≤ l x)
    (y : ∀ x, Subdivision.SSE (A x) (B x)) :
    ∃ k : X → ℕ, ∃ U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ,
      ∃ V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ,
      Small Γ.size k ∧ Compact Γ U ∧ Compact Γ V ∧ ∀ x,
      Accept (A x) (B x) (phase (ints (A x)^Linear.period (l x))) (Linear.period (l x))
        (U x) (V x) (k x) := by
  have h (x : X) := ShortLag.saturation (show Fintype.card (Fin (m x)) ≤ l x by
    simpa only [Fintype.card_fin] using e x) (ra x)
  have j (x : X) := ShortLag.saturation (show Fintype.card (Fin (n x)) ≤ l x by
    simpa only [Fintype.card_fin] using f x) (rb x)
  choose r U V k u v g p z using fun x => start (periodPositive _) (h x) (j x) (y x)
  obtain ⟨i,W,H,r₀,s,t,w,o⟩ := deliver (Few.fin a.dim) (Few.fin b.dim) (periodAccess c d).bound
    a.width (fun x => Linear.standard (h x)) u a.bound b.bound (fun _ => periodPositive _)
    ra v g p z
  exact ⟨_,_,_,r₀,s.compact a.dim b.dim,t.compact b.dim a.dim,fun x => ⟨_,⟨u x,w x⟩,o x⟩⟩

end WilliamsSSE.Paper.Machine
end
