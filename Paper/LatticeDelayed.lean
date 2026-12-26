import Paper.LatticeMeasuredTime

/-! # The uncorrected and corrected characters have compatible values -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}

def Delayed (a : System M k) (N : ℕ) (v : SG.Vector N) :=
  ∃ (i : ℕ) (t : SG.Vector N), Measured a.tick N t ∧ Measured (a.scale i) N (v+i • t)

theorem Measured.delayed (h : Measured a N v) : Delayed a N v := by
  obtain ⟨t,m⟩ := h.tick
  refine ⟨0,t,m,?_⟩
  rw [zero_smul,add_zero v]
  exact h.change rfl rfl (by simp [System.scale]) (by simp [System.scale])

theorem Delayed.unique (hn : 0 < N) (h : Delayed a N v) (q : Delayed a N w) : v=w := by
  obtain ⟨i,t,m,u⟩ := h
  obtain ⟨j,s,n,r⟩ := q
  obtain rfl := Measured.unique hn m n
  have p := u.scale_twice m hn j
  have b := r.scale_twice m hn i
  rw [add_comm j i] at b
  have g := Measured.unique hn p b
  rw [add_assoc,add_assoc w,add_comm (j • t)] at g
  exact add_right_cancel g

theorem Delayed.of_lattice
    [Module.Free ℤ M] [Module.Finite ℤ M] {a : System M (k+n+n)} (h : Carries a (b.scale n) f)
    (e : Function.Injective f) (u : Full f) (N : ℕ) :
    Delayed b N (a.character N - n • a.tick.character N) := by
  refine ⟨n,a.tick.character N,?_,?_⟩
  · exact Measured.via h.tick e u
  rw [sub_add_cancel]
  exact Measured.via h e u

end WilliamsSSE.Paper.LatticeCharacter
end
