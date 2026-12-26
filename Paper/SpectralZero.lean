import Paper.SpectralLag
import Paper.TransportPath
import Paper.SignedVector

/-! # The spectral criterion on all signed stationary automorphisms -/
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
variable {A : Matrix (Fin n) (Fin n) ℤ} {q : ℤ} {i : ℕ}

open Williams.PositiveDelay Stationary

theorem Vanishes.loop (z : Vanishes N p A) (hn : 0 < N)
    {U : Matrix (Fin n) (Fin n) ℤ} {v : SG.Vector N}
    (w : Signed.Chain (SG.rule N) A A U v) : v ∈ away p _ := by
  obtain ⟨_,r⟩ := Transport.Path.chain hn w (canonical _)
  rw [← r.sg]
  exact z r.models.1 r.models.2

theorem signed_zero {B : Signed.Mat n n} (hn : 0 < N) (v : Vanishes N p (ints B))
    {e : Stationary.D B ≃ₗ[ℤ] Stationary.D B} (s : StationaryIso e) :
    vector N s ∈ away p _ := by
  obtain ⟨U,a,u,_,w,r⟩ := vector_spec N s
  rw [r]
  exact (away p _).sub_mem (v.loop hn w) ((away p _).nsmul_mem (v.loop hn (time_step B N)) a)

theorem spectral_zero {B : Signed.Mat n n} (pp : Nat.Prime p) (u : p ≤ N)
    (h : ∀ i : ℕ, 0 < i → (p:ℤ)^((weight p N+1)*i) ∣
      (1-(X:Z) • cm (ints B)).det.coeff i)
    {e : Stationary.D B ≃ₗ[ℤ] Stationary.D B} (s : StationaryIso e) :
    vector N s ∈ away p _ := by
  refine signed_zero (pp.pos.trans_le u) (vanishing pp u ?_) s
  intro i w
  rw [← pow_mul]
  exact h i w

end WilliamsSSE.Paper.Spectral
end
