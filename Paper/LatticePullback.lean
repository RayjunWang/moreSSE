import Paper.LatticeKernels

/-! # Cancelling the two identical actions in a pullback -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {d : System E k} {w : E →ₗ[ℤ] E} {t : E →ₗ[ℤ] T}

theorem fst_maps (h : Sequence w t) (u : Carries b c g) (v : Carries d c t)
    (a : Carries d d w) : Carries d (joined u v).rest (fstKernel h g) := by
  constructor
  · intro x
    exact Subtype.ext (Prod.ext (map_zero b.A).symm (a.time x))
  · intro x
    exact Subtype.ext (Prod.ext (map_zero b.U).symm (a.up x))
  intro x
  exact Subtype.ext (Prod.ext (map_zero b.V).symm (a.down x))

theorem snd_maps (h : Sequence f g) (u : Carries b c g) (v : Carries d c t)
    (q : Carries a b f) : Carries a (joined u v).rest (sndKernel h t) := by
  constructor
  · intro x
    exact Subtype.ext (Prod.ext (q.time x) (map_zero d.A).symm)
  · intro x
    exact Subtype.ext (Prod.ext (q.up x) (map_zero d.U).symm)
  intro x
  exact Subtype.ext (Prod.ext (q.down x) (map_zero d.V).symm)

theorem pullback [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]
    [Module.Free ℤ E] [Module.Finite ℤ E]
    (hn : 0 < N) (s : Sequence f g) (u : Carries a b f) (v : Carries b c g)
    (h : Sequence w t) (l : Carries d d w) (r : Carries d c t) :
    b.character N=a.character N := by
  have x : Carries (joined v r).rest b (first g t) := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have y : Carries (joined v r).rest d (second g t) := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have q := exact_character hn (fst_seq h g) (fst_maps h v r l) x
  have z := exact_character hn (snd_seq s t) (snd_maps s v r u) y
  rw [z,add_comm] at q
  exact (add_left_cancel q).symm

end WilliamsSSE.Paper.LatticeCharacter
end
