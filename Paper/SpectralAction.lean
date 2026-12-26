import Paper.SpectralScale

/-! # Scaling arbitrary stationary self-comparisons on compatible presentations -/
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

theorem scale_action (hn : 0 < N) (c : ℕ)
    {φ : M →ₗ[Z] M} {ψ : T →ₗ[Z] T} (i : Function.Bijective φ)
    (j : Function.Bijective ψ) (p : Bridge.Pair P P (φ ∘ b) b)
    (q : Bridge.Pair Q Q (ψ ∘ v) v) (x : Model P b) (y : Model Q v)
    (t : P.det.coeff 0=1) (x₀ : Elementary.layer P 0=1) (y₀ : Elementary.layer Q 0=1)
    (f : (substY c).mapMatrix P=Q)
    (l : (substY c).mapMatrix p.L=q.L) (d : (substY c).mapMatrix p.D=q.D)
    {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    {g : Fin m → M} {s : Fin n → T} (r : Model (turn A) g) (w : Model (turn B) s) :
    price (SG.rule N) B B (ψ ∘ s) s = action hn c (price (SG.rule N) A A (φ ∘ g) g) := by
  let e : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  obtain ⟨a,b,e⟩ := scale_word e (by omega : 0 < N+1+(N+1)) c p q t f l d
  apply (encode_bijective hn).1
  apply Subtype.ext
  rw [action_spec,compare_action hn (Nat.lt_succ_self _) y₀ y j b w,
    compare_action hn (Nat.lt_succ_self _) x₀ x i a r,e,← MonoidHom.comp_apply,
    push_comp,down_scale,← push_comp,MonoidHom.comp_apply]

end WilliamsSSE.Paper.Spectral
end
