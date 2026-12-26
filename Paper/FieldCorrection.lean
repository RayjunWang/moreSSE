import Paper.FieldInduction

/-! # Removing the clearing power in every primary component -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable {ι : Type} [Fintype ι] [FiniteDimensional ℚ M]
variable {L : ι → Place}

theorem Place.scaled (a : Place) (s : System M k) (n : ℕ) :
    a.det (s.scale n) = a.det s.tick ^ n * a.det s := by
  unfold Place.det
  simp only [System.rscale]
  have u : Commute s.time s.time := Commute.refl _
  exact (Primary.primaryDet_mul a.α (u.pow_right n) s.commute_up).trans
    (congrArg (· * Primary.primaryDet a.α s.commute_up) (Primary.primaryDet_power a.α u n))

theorem Formula.correct {w : SG.Vector N} (hn : 0<N)
    (p : Formula L s.tick w) (q : Formula L (s.scale n) (v+n • w)) :
    Formula L s v := by
  have r (i : ι) := xi_pow hn (L i).integral (p.1 i) n
  have t (i : ι) : Allowed (L i).α ((L i).det s) := by
    have h := (r i).1.inv.mul (q.1 i)
    rwa [Place.scaled,inv_mul_cancel_left₀ (r i).1.ne] at h
  refine ⟨t,?_⟩
  apply add_right_cancel (b:=n • w)
  rw [q.2,p.2,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Place.scaled,xi_mul hn (L i).integral (r i).1 (t i),(r i).2,add_comm]

theorem Delayed.formula (hn : 0<N) (l : Covers L s.time)
    (e : Function.Injective s.A) (p : Delayed s N v) : Formula L s v := by
  obtain ⟨n,w,a,b⟩ := p
  exact Formula.correct hn (a.formula hn l e) (b.formula hn l e)

theorem Admits.formula [Module.IsTorsionFree ℤ M] {D : Submodule ℤ M}
    (hn : 0<N) (l : Covers L s.time) (e : Function.Injective s.A) (p : Admits s D) :
    Formula L s (p.character N) :=
  (p.realizes N).formula hn l e

end WilliamsSSE.Paper.LatticeCharacter
end
