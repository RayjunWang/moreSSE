import Paper.LatticeDelay

/-! # The character of an action with a full integral realization -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}

inductive Measured (a : System M k) (N : ℕ) : SG.Vector N → Prop
  | via {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
      {b : System L k} {f : L →ₗ[ℤ] M} (t : Carries b a f)
      (e : Function.Injective f) (z : Full f) : Measured a N (b.character N)

theorem Measured.unique (hn : 0 < N) (p : Measured a N v) (q : Measured a N w) : v=w := by
  obtain ⟨t,e,z⟩ := p
  obtain ⟨s,d,r⟩ := q
  have r' := independent (Nat.succ_pos k) hn t.bump s.bump e d z r
  exact r'

theorem Measured.change {a' : System M n} (p : Measured a N v) (t : k=n)
    (e : a.A=a'.A) (u : a.U=a'.U) (b : a.V=a'.V) : Measured a' N v := by
  subst n
  have r : a=a' := by
    cases a
    cases a'
    simp_all
  rwa [← r]

theorem Measured.tick (p : Measured a N v) : ∃ t, Measured a.tick N t := by
  obtain ⟨h,e,z⟩ := p
  exact ⟨_,.via h.tick e z⟩

theorem Measured.one (h : Measured a N v) (e : a.U=1) : v=0 := by
  obtain @⟨L,_,_,_,b,f,t,x,_⟩ := h
  have g : b.U=1 := LinearMap.ext fun i => x ((t.up i).trans (by rw [e];rfl))
  rw [System.character,g,theta_one]

end WilliamsSSE.Paper.LatticeCharacter
end
