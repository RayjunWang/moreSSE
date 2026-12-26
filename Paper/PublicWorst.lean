import Paper.PublicFixed

/-!
# One negligible bound for every true statement, witness and auxiliary input

The exceptional parameter threshold may depend on the verifier,
session bound and observer. It is independent of all inputs at that length.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Privacy
open Rates Binding Codec Protocol Game
open scoped Classical
variable {A B : ℕ → Type} {u s w : ℕ → ℕ}
variable {Q : Ports A} {R : Ports B} {G : ∀ n, Generator (level n)}
variable {V : Verifier u A B}
variable [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]

theorem simultaneous (hG : Identification G) (hs : Poly s) {F : Observer u w A}
    (hF : Efficient Q F) (hw : Poly w) (hV : Cost Q R V) :
    ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ n (x : TrueCase (level n) (u n)),
      (advantage V G s F n x : ℝ) ≤ δ n := by
  choose x hx using fun n => worst (level n) (u n) (advantage V G s F n)
  refine ⟨_, at_inputs hG hs hF hw hV x, ?_⟩
  intro n y
  exact_mod_cast hx n y

open Filter in
theorem inverse_powers (hG : Identification G) (hs : Poly s) {F : Observer u w A}
    (hF : Efficient Q F) (hw : Poly w) (hV : Cost Q R V) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ x : TrueCase (level n) (u n),
      (advantage V G s F n x : ℝ) < 1 / ((n : ℝ) + 1)^k := by
  obtain ⟨δ, hδ, he⟩ := simultaneous hG hs hF hw hV
  filter_upwards [(negligible_iff hδ.1).mp hδ k hk] with n hn
  exact fun x => (he n x).trans_lt ((le_abs_self (δ n)).trans_lt hn)

end SSEID.Circuit.Privacy
end
