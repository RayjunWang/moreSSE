import Paper.OrbitDefinite

/-! # Equivalence of the finite test with annihilation by the small factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}
open scoped ComplexOrder

theorem scaled (X : Sq k) (a : ℂ) (v : Col k) :
    pairing X (a • v) (a • v) = (star a*a)*pairing X v v := by
  rw [pairing,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,pairing,mul_assoc]

theorem Test.excludes (p : Test T) (w : T *ᵥ v = a • v) (h : 1 ≤ ‖a‖)
    (t : v ≠ 0) : False := by
  obtain ⟨X,q,b⟩ := p.2
  have e := dotProduct_star_self_pos_iff.mpr t
  rw [← dissipation q,sub_pos,w,scaled] at e
  have y : 1 ≤ star a*a := by
    change 1 ≤ (starRingEnd ℂ) a*a
    rw [Complex.conj_mul']
    exact one_le_pow₀ (by exact_mod_cast h)
  have j : 0 < pairing X v v := (posDef_iff_dotProduct_mulVec.mp b).2 t
  exact e.not_ge (le_mul_of_one_le_left j.le y)

theorem geom_nonzero (q : Recurs (geometric a) c) : init (geometric a) k ≠ 0 := by
  intro t
  have b := q.unique (recurs_zero c) (fun i hi => congrFun t ⟨i,hi⟩)
  have m := congrFun b 0
  simp [geometric] at m

theorem Test.reject (p : Test (companion x k)) (h : Least x c)
    (q : Recurs (geometric a) c) (w : 1 ≤ ‖a‖) : False :=
  p.excludes (h.eigen q) w (geom_nonzero q)

theorem criterion (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (q : 0 ≤ A) (g : Seed x l.length A) (e : Kills (l++r) x)
    (z : Least x c) : Test (companion x k) ↔ Kills l x := by
  constructor
  · intro b
    rcases alternative z.recurrence e s with w|⟨a,f,j⟩
    · exact w
    exact (b.reject z j (s a f)).elim
  intro w
  exact (z.vanishes (sums h p q g w).of_norm.tendsto_atTop_zero).test

end WilliamsSSE.Paper.Orbit
end
