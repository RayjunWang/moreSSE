import Paper.UpperPresentation

/-! # Additivity of the integral character on a preserved summand and its quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}
variable {r : (I ⊕ J) ≃ K} {W : Matrix K K R}
  {P : Matrix I I Z} {Q : Matrix J J Z} {F : Matrix K K Z} {N : ℕ}
open Williams.Layer Layers Polynomial
variable {M : Type} [AddCommGroup M] [Module Z M] {m n : ℕ}
  {A₀ U₀ V₀ : Matrix (Fin n) (Fin n) ℤ} {g : Fin n → M}
variable {A₁ U₁ V₁ : Matrix (Fin m) (Fin m) ℤ}
  {A₂ U₂ V₂ : Matrix (Fin l) (Fin l) ℤ} {α : (Fin n ⊕ Fin m) ≃ Fin l}

theorem additivity (hn : 0 < N) (a : Flags α A₂ A₀ A₁)
    (u : Flags α U₂ U₀ U₁) (v : Flags α V₂ V₀ V₁)
    (x : A₀*U₀=U₀*A₀) (y : A₁*U₁=U₁*A₁) (z : A₂*U₂=U₂*A₂)
    (s : V₀*U₀=A₀^k) (t : V₁*U₁=A₁^k) (w : V₂*U₂=A₂^k) :
    value N A₂ U₂ = value N A₀ U₀ + value N A₁ U₁ :=
  (certificate hn z w).additive (certificate hn x s) (certificate hn y t)
    a.padded (a.pair_left u v k) (u.pair_right v k)

end WilliamsSSE.Paper.Upper
end
