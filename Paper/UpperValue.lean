import Paper.UpperCertified

/-! # The comparison certificate for an integral time-commuting map -/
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

def value (N : ℕ) (A U : Matrix (Fin n) (Fin n) ℤ) : SG.Vector N :=
  price (SG.rule N) A A (generators (turn A)) (Marks.cols (generators (turn A)) (cm U))

open Spectral in
theorem certificate_model (hn : 0 < N) (h : A₀*U₀=U₀*A₀) (t : V₀*U₀=A₀^k)
    (x : Model (turn A₀) g) :
    Certified hn (pad (turn A₀))
      (left (turn A₀) (cm U₀) (tail A₀ k) ((X:Z)^k • cm V₀))
      (right (cm U₀) ((X:Z)^k • cm V₀))
      (price (SG.rule N) A₀ A₀ g (Marks.cols g (cm U₀))) := by
  have y := model_after h t x
  obtain ⟨φ,l,i⟩ := Phase.transfer_names x y
  have r : (pad (turn A₀)).det.coeff 0=1 := by
    rw [pad,det_fromBlocks_zero₂₁,det_one,mul_one]
    exact turn_det A₀
  refine .ofPair (blocks (Spectral.commute h) (delayed t) (turn_det _) (start _) x l.symm) r ?_
  intro e z
  have a := compare_action hn (Nat.lt_succ_self N) (padded_based (start A₀)) (padded x) i z x
  rw [l,price_neg _ x y] at a
  exact a

open Spectral in
theorem certificate (hn : 0 < N) (h : A₀*U₀=U₀*A₀) (t : V₀*U₀=A₀^k) :
    Certified hn (pad (turn A₀))
      (left (turn A₀) (cm U₀) (tail A₀ k) ((X:Z)^k • cm V₀))
      (right (cm U₀) ((X:Z)^k • cm V₀)) (value N A₀ U₀) :=
  certificate_model hn h t (canonical _)

end WilliamsSSE.Paper.Upper
end
