import Paper.LatticeSystem
import Paper.LatticeExactBasis

/-! # Additivity on short exact sequences of integral systems -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]

variable [Module.Free ℤ T] [Module.Finite ℤ T]

theorem exact_character (hn : 0 < N) (s : Sequence f g) (u : Carries a b f) (v : Carries b c g) :
    b.character N = a.character N + c.character N := by
  obtain ⟨e,l,r⟩ := s.split
  let p := finBasis ℤ M
  let q := finBasis ℤ T
  let o := Fintype.equivFin (Fin (finrank ℤ M) ⊕ Fin (finrank ℤ T))
  let z := ((p.prod q).map e).reindex o
  have h := flags l r p q o u.time v.time
  have y := flags l r p q o u.up v.up
  have w := flags l r p q o u.down v.down
  rw [System.character,theta_basis N z b.comm b.left]
  exact Upper.additivity hn h y w (commuted p a.comm) (commuted q c.comm) (commuted z b.comm)
    (delayed p a.left) (delayed q c.left) (delayed z b.left)

end WilliamsSSE.Paper.LatticeCharacter
end
