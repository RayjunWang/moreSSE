import Paper.UpperValue

/-! # Basis independence and composition for the integral character -/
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

theorem value_model (N : ℕ) (x : Model (turn A₀) g)
    (y : Model (turn A₀) (Marks.cols g (cm U₀))) :
    value N A₀ U₀ = price (SG.rule N) A₀ A₀ g (Marks.cols g (cm U₀)) := by
  obtain ⟨φ,r,i⟩ := Phase.transfer_names x (canonical _)
  unfold value
  rw [← r,← cols_map,price_transfer φ _ x y (Phase.names_model x i)]

theorem value_one (N : ℕ) (A₀ : Matrix (Fin n) (Fin n) ℤ) : value N A₀ 1=0 := by
  rw [value,cm,Matrix.map_one _ (map_zero _) (map_one _),cols_id,price_refl _ (canonical _)]

theorem value_mul (N : ℕ) (h : A₀*U₀=U₀*A₀) (t : V₀*U₀=A₀^k)
    {C D : Matrix (Fin n) (Fin n) ℤ} (u : A₀*C=C*A₀) (v : D*C=A₀^j) :
    value N A₀ (U₀*C) = value N A₀ U₀ + value N A₀ C := by
  have x := canonical (turn A₀)
  have y := Spectral.model_after h t x
  have z := Spectral.model_after u v y
  rw [value_model N y z,value,cm_mul,cols_mul,price_add _ x y z]
  rfl

theorem value_transport (N : ℕ) (h : A₀*U₀=U₀*A₀) (t : V₀*U₀=A₀^k)
    {D : Matrix (Fin n) (Fin m) ℤ} {E : Matrix (Fin m) (Fin n) ℤ}
    (a : A₀*D=D*A₁) (b : A₁*E=E*A₀) (p : D*E=A₀^j) (q : E*D=A₁^j)
    (w : U₀*D=D*U₁) : value N A₀ U₀=value N A₁ U₁ := by
  have x := canonical (turn A₀)
  have y := Spectral.model_after h t x
  have d := x.transfer a b p q
  obtain ⟨φ,f,i⟩ := Phase.transfer_names x y
  have e := Phase.names_model d i
  rw [cols_map,f,← cols_mul,← cm_mul,w,cm_mul,cols_mul] at e
  rw [value_model N x y,value_model N d e,price_neg _ y x,price_neg _ e d]
  have r := Phase.same_bill N φ x d (Phase.names_model x i) (Phase.names_model d i)
  rw [cols_map,f,← cols_mul,← cm_mul,w,cm_mul,cols_mul] at r
  exact congrArg Neg.neg r

end WilliamsSSE.Paper.Upper
end
