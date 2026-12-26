import Paper.LatticeIntersection

/-! # Exact additivity with a rational invariant subspace -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}
variable {d : System E k} {i : E →ₗ[ℤ] H} {p : E →ₗ[ℤ] T}

theorem intersection_carries (s : Sequence f g) (u : Carries a b f)
    (l : Carries d b i) (r : Carries b c g) :
    Carries (l.trans r).kernel.rest a (s.intersection i) := by
  constructor
  · intro x
    apply s.inj
    rw [s.included,u.time,s.included]
    exact l.time x.val
  · intro x
    apply s.inj
    rw [s.included,u.up,s.included]
    exact l.up x.val
  intro x
  apply s.inj
  rw [s.included,u.down,s.included]
  exact l.down x.val

theorem Measured.split [Module.IsTorsionFree ℤ T] (hn : 0 < N)
    (s : Sequence f g) (l : Carries a b f) (r : Carries b c g) (h : Measured b N v) :
    ∃ x y, Measured a N x ∧ Measured c N y ∧ v=x+y := by
  obtain @⟨L,_,_,_,d,i,t,e,j⟩ := h
  let p := g.comp i
  let q := t.trans r
  have eq := exact_character hn (image_sequence p) q.kernel.into q.to_image
  exact ⟨_,_,.via (intersection_carries s l t r) (intersection_inj s e) (intersection_full s j),
    .via q.range.into Subtype.val_injective (image_full j s.onto),eq⟩

theorem Delayed.split [Module.IsTorsionFree ℤ T] (hn : 0 < N)
    (s : Sequence f g) (l : Carries a b f) (r : Carries b c g) (h : Delayed b N v) :
    ∃ x y, Delayed a N x ∧ Delayed c N y ∧ v=x+y := by
  obtain ⟨i,t,m,u⟩ := h
  obtain ⟨d,e,q,j,ht⟩ := m.split hn s l.tick r.tick
  obtain ⟨x,y,b,c,hv⟩ := u.split hn s (l.scale i) (r.scale i)
  refine ⟨x-i • d,y-i • e,⟨i,d,q,?_⟩,⟨i,e,j,?_⟩,?_⟩
  · rw [sub_add_cancel]
    exact b
  · rw [sub_add_cancel]
    exact c
  rw [ht,smul_add] at hv
  calc
    v = (x+y)-(i • d+i • e) := eq_sub_of_add_eq hv
    _ = _ := by abel

end WilliamsSSE.Paper.LatticeCharacter
end
