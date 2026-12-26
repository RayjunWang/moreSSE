import Paper.QueryComponent
import Paper.RegisterCost

/-! # Exact-period counts from a bounded table of traces -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
open Finset WilliamsSSE.Periods
variable {N d : X → ℕ} {F : ∀ x, SG.Vector (N x)}

theorem census_trace {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) (k : ℕ) :
    (A^(k+1)).trace =
      (∑ j ∈ range k, if j+1 ∣ k+1 then count (j+1) A else 0) + count (k+1) A := by
  have e : (A^(k+1)).trace =
      ∑ j ∈ range (k+1), if j+1 ∣ k+1 then count (j+1) A else 0 := by
    rw [Streams.trace_eq_sum,← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,Nat.succ_ne_zero _⟩
    · exact fun _ _ _ _ h => Nat.succ.inj h
    · intro j hj
      have v := Nat.pos_of_mem_divisors hj
      have b := Nat.dvd_of_mem_divisors hj
      have c := Nat.le_of_dvd (Nat.succ_pos _) b
      exact ⟨j-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
        by rwa [Nat.sub_add_cancel v]⟩,Nat.sub_add_cancel v⟩
    · exact fun _ _ => (Streams.exact_count _ _).symm
  simpa only [sum_range_succ, dvd_refl, ↓reduceIte] using e

theorem Data.naturals (a : Data Γ A η) (s : Short Γ k)
    (r : Can Γ k) {i j : ∀ x, Fin (m x)} (u : Index Γ i) (v : Index Γ j) :
    Can Γ fun x => (A x^k x) (i x) (j x) := by
  have c := (a.table.pow r a.order).get u v
  have f : Read Γ (fun x => (A x^k x) (i x) (j x)) :=
    c.abs.congr fun x => by
      rw [← ints_pow,ints_apply,Int.natAbs_natCast]
  have p := ((a.order.add a.bits).mul r)
  refine f.bounded ((Can.lit 2).power p ((a.dim.add a.width).mul s)) fun x => ?_
  simpa only [zero_add] using (Prescription.Growth.initial (a.bound x)
    (show Fintype.card (Fin (m x))+η x ≤ m x+η x by simp)) (k x) (i x) (j x)

theorem Data.trace (a : Data Γ A η) (s : Short Γ k) (r : Can Γ k) :
    Can Γ (fun x => (A x^k x).trace) := by
  refine a.order.sumFin (u:=fun x i => (A x^k x) i i) ?_
  intro Y Δ v i u
  exact (a.pull v).naturals (s.pull v) (r.pull v) u u

end WilliamsSSE.Paper.Machine
end
