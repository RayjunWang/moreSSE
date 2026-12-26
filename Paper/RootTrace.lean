import Paper.RootComponent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The complex trace formula with algebraic multiplicities
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

theorem nil_root (h : ∀ a ∈ M.charpoly.roots, a = 0) : IsNilpotent M := by
  have e := (IsAlgClosed.splits _).eq_prod_roots_of_monic M.charpoly_monic
  have q : (M.charpoly.roots.map fun a => X - C a) =
      M.charpoly.roots.map (fun _ => (X : ℂ[X])) :=
    Multiset.map_congr rfl (fun a ha => by rw [h a ha,map_zero,sub_zero])
  rw [q,Multiset.map_const',Multiset.prod_replicate] at e
  refine ⟨M.charpoly.roots.card,?_⟩
  have w := Matrix.aeval_self_charpoly M
  rw [e,map_pow,Polynomial.aeval_X] at w
  exact w

def nonzeroCount (M : Matrix I I ℂ) :=
  (M.charpoly.roots.filter (fun a => a ≠ 0)).card

theorem count_drop (h : ({0} : Multiset ℂ) + M.charpoly.roots = T.charpoly.roots + {z})
    (p : z ≠ 0) : nonzeroCount T < nonzeroCount M := by
  have g := congrArg (fun l : Multiset ℂ => (l.filter (fun a => a ≠ 0)).card) h
  simp [Multiset.filter_add,Multiset.filter_singleton,p] at g
  exact Nat.lt_of_succ_le (le_of_eq g.symm)

def spectralSum (M : Matrix I I ℂ) (k : ℕ) :=
  (M.charpoly.roots.map (fun z => z^k)).sum

theorem sum_delete (h : ({0} : Multiset ℂ) + M.charpoly.roots = T.charpoly.roots + {z})
    (hk : 0 < k) : spectralSum M k = spectralSum T k + z^k := by
  have g := congrArg (fun l : Multiset ℂ => (l.map (fun z => z^k)).sum) h
  simpa only [spectralSum,Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,
    Multiset.sum_singleton,zero_pow hk.ne',zero_add] using g

theorem sum_nil (h : ∀ a ∈ M.charpoly.roots, a = 0) (hk : 0 < k) :
    spectralSum M k = 0 := by
  have q : (M.charpoly.roots.map fun a => a^k) = M.charpoly.roots.map (fun _ => (0 : ℂ)) :=
    Multiset.map_congr rfl (fun a ha => by rw [h a ha,zero_pow hk.ne'])
  rw [spectralSum,q,Multiset.sum_map_zero]

theorem trace_formula (M : Matrix I I ℂ) (hk : 0 < k) :
    trace (M^k) = spectralSum M k := by
  induction h : nonzeroCount M using Nat.strong_induction_on generalizing M with
  | h d ih =>
    by_cases n : ∀ a ∈ M.charpoly.roots, a = 0
    · rw [sum_nil n hk]
      exact (Matrix.isNilpotent_trace_of_isNilpotent
        ((nil_root n).pow_of_pos hk.ne')).eq_zero
    push Not at n
    obtain ⟨z,hz,e⟩ := n
    obtain ⟨T,P,rfl,q,g,t,w⟩ := component hz
    have a := ih (nonzeroCount T) (h ▸ count_drop w e) T rfl
    rw [trace_delete q g t hk,sum_delete w hk,a]

end WilliamsSSE.Paper.PeriodEstimate
end
