import Paper.PhaseGap

/-! # Testing the phase relation without the large common power -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseOrder
open Matrix Williams Williams.Components
variable {I : Type} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℕ} {x y : I} {n m d L p q g : ℕ}

def Route (A : Matrix I I ℕ) (x y : I) (L d : ℕ) :=
  ∃ n, (A^n) x y ≠ 0 ∧ Nat.ModEq L n d

def SmallTest (A : Matrix I I ℕ) (x y : I) (g d : ℕ) :=
  ∃ n < g * Fintype.card I, (A^n) x y ≠ 0 ∧ n%g = d%g

theorem route_iff (u : Gap A x p) (v : Gap A y q) (a : 0<p)
    (b : p ∣ L) (h : 0<L) (d : ℕ) :
    Route A x y L d ↔ SmallTest A x y (Nat.gcd p q) d := by
  constructor
  · rintro ⟨n,e,g⟩
    have r := Nat.gcd_pos_of_pos_left q a
    obtain ⟨m,s,j,t⟩ := residue_short r e
    exact ⟨m,s,t,j.trans (g.of_dvd (dvd_trans (Nat.gcd_dvd_left p q) b))⟩
  rintro ⟨n,_,e,g⟩
  exact padded u v h e g

theorem phase_order (u : Gap A x p) (v : Gap A y q) (a : 0<p)
    (b : p ∣ L) (h : 0<L) :
    (∃ n, (A^n) x y ≠ 0 ∧ L ∣ n) ↔
    ∃ n < Nat.gcd p q * Fintype.card I, (A^n) x y ≠ 0 ∧ Nat.gcd p q ∣ n := by
  simpa [Route,SmallTest,Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using route_iff u v a b h 0

end WilliamsSSE.Paper.PhaseOrder
end
