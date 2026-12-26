import Paper.UpperValue
import Paper.UpperShuffle

/-! # Splitting the polynomial presentation pair into its two diagonal parts -/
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

open Polynomial
variable {A₀ U₀ V₀ : Matrix I I ℤ} {A₁ U₁ V₁ : Matrix J J ℤ}
  {A₂ U₂ V₂ : Matrix K K ℤ}

namespace Flags

theorem constants (a : Flags r A₂ A₀ A₁) : Flags r (cm A₂) (cm A₀) (cm A₁) :=
  a.map (Polynomial.C : ℤ →+* Z)

theorem present (a : Flags r A₂ A₀ A₁) : Flags r (turn A₂) (turn A₀) (turn A₁) :=
  (one r).sub (a.constants.smul X)

theorem series (a : Flags r A₂ A₀ A₁) (k : ℕ) :
    Flags r (Spectral.tail A₂ k) (Spectral.tail A₀ k) (Spectral.tail A₁ k) :=
  (Flags.sum (range k) (fun i => (a.constants.smul X).pow i)).neg

theorem padded (a : Flags r A₂ A₀ A₁) :
    Flags (shuffle r) (Spectral.pad (turn A₂)) (Spectral.pad (turn A₀))
      (Spectral.pad (turn A₁)) :=
  a.present.blocks (zero _) (zero _) (one _)

open Spectral in
theorem pair_left (a : Flags r A₂ A₀ A₁) (u : Flags r U₂ U₀ U₁) (v : Flags r V₂ V₀ V₁)
    (k : ℕ) : Flags (shuffle r)
      (left (turn A₂) (cm U₂) (tail A₂ k) ((X:Z)^k • cm V₂))
      (left (turn A₀) (cm U₀) (tail A₀ k) ((X:Z)^k • cm V₀))
      (left (turn A₁) (cm U₁) (tail A₁ k) ((X:Z)^k • cm V₁)) :=
  u.constants.blocks a.present (a.series k) (v.constants.smul (X^k))

open Spectral in
theorem pair_right (u : Flags r U₂ U₀ U₁) (v : Flags r V₂ V₀ V₁) (k : ℕ) :
    Flags (shuffle r)
      (right (cm U₂) ((X:Z)^k • cm V₂))
      (right (cm U₀) ((X:Z)^k • cm V₀))
      (right (cm U₁) ((X:Z)^k • cm V₁)) :=
  u.constants.blocks (one _) (((v.constants.smul (X^k)).mul u.constants).sub (one _))
    (v.constants.smul (X^k))

end Flags

end WilliamsSSE.Paper.Upper
end
