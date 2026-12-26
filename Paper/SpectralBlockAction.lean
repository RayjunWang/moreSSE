import Paper.SpectralMap

/-! # The character of an automorphism given by a commuting block -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M T : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  {k c p n m N l : ℕ} {P Q L D : Matrix I I Z} {e : I ↪ ℕ}
  {a b : I → M} {u v : I → T}
variable {U E H : Matrix I I Z}

theorem block_action (hn : 0 < N) (c : ℕ) (f : U*P=P*U) (g : E*P=H*U-1)
    (t : P.det.coeff 0=1) (x₀ : Elementary.layer P 0=1)
    (y₀ : Elementary.layer ((substY c).mapMatrix P) 0=1)
    {φ : M →ₗ[Z] M} {ψ : T →ₗ[Z] T} (i : Function.Bijective φ)
    (j : Function.Bijective ψ) (x : Model P b) (y : Model ((substY c).mapMatrix P) v)
    (s : Marks.cols b U=φ ∘ b) (u : Marks.cols v ((substY c).mapMatrix U)=ψ ∘ v)
    {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    {r : Fin m → M} {w : Fin n → T} (ar : Model (turn A) r) (bw : Model (turn B) w) :
    price (SG.rule N) B B (ψ ∘ w) w = action hn c (price (SG.rule N) A A (φ ∘ r) r) := by
  have h : ((substY c).mapMatrix P).det.coeff 0=1 := by
    rw [← RingHom.map_det,value_at_zero,t]
  have pd : (pad P).det.coeff 0=1 := by
    rw [pad,det_fromBlocks_zero₂₁,det_one,mul_one,t]
  exact scale_action hn c i j (blocks f g t x₀ x s)
    (blocks (map_comm _ f) (map_eqn _ g) h y₀ y u)
    (padded x) (padded y) pd (padded_based x₀) (padded_based y₀)
    (padded_subst P c) (mapL _ _ _ _ _) (mapR _ _ _) ar bw

theorem block_price (hn : 0 < N) (c : ℕ)
    {P U H E : Matrix (Fin n) (Fin n) Z} (f : U*P=P*U) (g : E*P=H*U-1)
    {A B : Matrix (Fin n) (Fin n) ℤ} (a : P=turn A) (d : (substY c).mapMatrix P=turn B)
    {r : Fin n → M} {w : Fin n → T} (x : Model (turn A) r) (y : Model (turn B) w)
    (x' : Model (turn A) (Marks.cols r U))
    (y' : Model (turn B) (Marks.cols w ((substY c).mapMatrix U))) :
    price (SG.rule N) B B w (Marks.cols w ((substY c).mapMatrix U)) =
      action hn c (price (SG.rule N) A A r (Marks.cols r U)) := by
  have init (A : Matrix (Fin n) (Fin n) ℤ) : Elementary.layer (turn A) 0=1 := by
    change Elementary.aug.mapMatrix (turn A) = 1
    rw [Bridge.turn,map_sub,map_one,sub_eq_self]
    ext i j
    simp [Elementary.aug]
  have xb := init A
  have yb := init B
  obtain ⟨φ,l,i⟩ := Phase.transfer_names x x'
  obtain ⟨ψ,z,j⟩ := Phase.transfer_names y y'
  have q := block_action hn c f g (by rw [a];exact turn_det A) (by rw [a];exact xb)
    (by rw [d];exact yb) i j (a.symm ▸ x) (d.symm ▸ y) l.symm z.symm x y
  rw [l,z,price_neg _ x x',price_neg _ y y',map_neg,neg_inj] at q
  exact q

end WilliamsSSE.Paper.Spectral
end
