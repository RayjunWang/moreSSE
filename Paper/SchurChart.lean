import Paper.SchurPush

/-! # The same matrix chart at every truncation level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Williams.Congruence.Slots
open Williams.Congruence
variable {n d m : ℕ}
open WilliamsSSE.Bridge
variable {P Q : Matrix (Fin n) (Fin n) Z} {e : Fin n ↪ ℕ}

def chart (N k : ℕ) (e : Fin n ↪ ℕ) (P : Matrix (Fin n) (Fin n) Z) :=
  lift k (List.ofFn e) (put e ((reduce N).mapMatrix P))

theorem clean_chart (h : 0 < N) (e : Fin n ↪ ℕ) (c : Elementary.layer P 0=1) :
    Clean h (List.ofFn e) (put e ((reduce N).mapMatrix P)) := by
  intro i u j v
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp v
  rw [put_named]
  change aug h (reduce N (P i j))=_
  rw [aug_reduce,← Polynomial.coeff_zero_eq_eval_zero]
  change Elementary.layer P 0 i j=_
  simp [c,Matrix.one_apply,e.injective.eq_iff]

theorem chart_preserves (h : 0 < N) (e : Fin n ↪ ℕ) (c : Elementary.layer P 0=1)
    (t : k ∉ List.ofFn e) :
    Preserves e (chart N k e P) ((reduce N).mapMatrix P) := by
  have w := (clean_chart h e c).admits (List.nodup_ofFn.mpr e.injective)
  simpa only [chart,on_cut] using preserves e w t

theorem chart_eq (g : (reduce N).mapMatrix P=(reduce N).mapMatrix Q) :
    chart N k e P=chart N k e Q := by rw [chart,chart,g]

theorem chart_drop (u : m ≤ N) (v : 0 < m) (c : Elementary.layer P 0=1) :
    push (downgrade u) (chart N k e P)=chart m k e P := by
  have w := (clean_chart (v.trans_le u) e c).admits (List.nodup_ofFn.mpr e.injective)
  rw [chart,chart,push_lift u w v]
  apply congruent
  apply on_slots
  intro i j
  rw [image,put_named]
  exact downgrade_reduce u (P i j)

theorem comparison_drop (u : m ≤ N) (v : 0 < m) (c : Elementary.layer P 0=1)
    (a : Elementary.layer Q 0=1) (z w : St Z) :
    push (downgrade u)
      (Character.comparison (reduce N) (chart N k e P) (chart N k e Q) z w)=
      Character.comparison (reduce m) (chart m k e P) (chart m k e Q) z w := by
  have r (y : St Z) : push (downgrade u) (push (reduce N) y) = push (reduce m) y := by
    rw [← MonoidHom.comp_apply,push_comp,show (downgrade u).comp (reduce N)=reduce m from
      RingHom.ext (downgrade_reduce u)]
  simp only [Character.comparison,map_mul,map_inv,chart_drop u v c,chart_drop u v a,r]

end WilliamsSSE.Paper.SchurLift
end
