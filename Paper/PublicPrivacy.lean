import Paper.PublicWorst

/-!
# The simulator precedes the choice of observer

Its inputs are two fixed-width matrices, a polynomial-length auxiliary
string and fresh coins. Its output includes a failure symbol.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Privacy
open Rates Binding Codec Protocol Game
open scoped Classical

def AuxiliaryPrivacy (G : ∀ n, Generator (level n)) : Prop :=
  ∀ {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
      {u s : ℕ → ℕ} {Q : Ports A} {R : Ports B} {V : Verifier u A B},
    Cost Q R V → Poly s →
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair (givenBits u) (Circuit.pair R (training level s))) (opt Q)
      (fun n x => simulate V G s n x.1 x.2) ∧
    ∀ {w : ℕ → ℕ} {F : Observer u w A}, Poly w → Efficient Q F →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ n (x : TrueCase (level n) (u n)),
        (advantage V G s F n x : ℝ) ≤ δ n

theorem auxiliary {G : ∀ n, Generator (level n)} (hG : Identification G) :
    AuxiliaryPrivacy G := by
  intro A B hA hB hB' u s Q R V hV hs
  obtain ⟨ht, hc⟩ := public_simulator hV hG.size hs
  refine ⟨ht, hc, ?_⟩
  intro w F hw hF
  exact simultaneous hG hs hF hw hV

theorem identification_auxiliary (hw : HardSSE) :
    ∃ G, Identification G ∧ AuxiliaryPrivacy G := by
  obtain ⟨G, hG⟩ := identification hw
  exact ⟨G, hG, auxiliary hG⟩

end SSEID.Circuit.Privacy
end
