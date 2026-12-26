import Paper.SpectralShears

/-! # Entrywise substitution of the two block matrices -/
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

theorem mapL (φ : Z →+* Z) (P U E H : Matrix I I Z) :
    φ.mapMatrix (left P U E H) =
      left (φ.mapMatrix P) (φ.mapMatrix U) (φ.mapMatrix E) (φ.mapMatrix H) := by
  exact fromBlocks_map _ _ _ _ _

theorem mapR (φ : Z →+* Z) (U H : Matrix I I Z) :
    φ.mapMatrix (right U H) = right (φ.mapMatrix U) (φ.mapMatrix H) := by
  have e := mapL φ 1 U (H*U-1) H
  rw [map_one,map_sub,map_one,map_mul] at e
  exact e

theorem map_comm (φ : Z →+* Z) (f : U*P=P*U) :
    φ.mapMatrix U * φ.mapMatrix P = φ.mapMatrix P * φ.mapMatrix U := by
  rw [← map_mul,f,map_mul]

theorem map_eqn (φ : Z →+* Z) (g : E*P=H*U-1) :
    φ.mapMatrix E * φ.mapMatrix P = φ.mapMatrix H * φ.mapMatrix U - 1 := by
  rw [← map_mul,g,map_sub,map_mul,map_one]

end WilliamsSSE.Paper.Spectral
end
