import Paper.SmallPeriods

/-! # At level three the allowed subgroup is the kernel of one projection -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {l : List ℕ} {c : PairTable}
open WilliamsSSE.Periods

open scoped Fin.CommRing Fin.NatCast

def thirdDigit : SG.Vector 3 →+ Fin 3 where
  toFun v := v (Fin.last 2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem third_onto : Function.Surjective thirdDigit :=
  fun v => ⟨SG.rotation 3 3 v,rfl⟩

theorem third_index : thirdDigit.ker.index = 3 := by
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr third_onto]
  simp

theorem third_primary : Dilation.away 3 (SG.Vector 3) ≤ thirdDigit.ker := by
  intro v e
  obtain ⟨n,h,b⟩ := e
  have t : n • (thirdDigit v) = 0 := by rw [← map_nsmul,b,map_zero]
  have u : 3 ∣ n*(thirdDigit v).val := by
    rw [← Fin.natCast_eq_zero,Nat.cast_mul,Fin.cast_val_eq_self,← nsmul_eq_mul]
    exact t
  have c := h.dvd_of_dvd_mul_left u
  exact AddMonoidHom.mem_ker.mpr (Fin.ext ((Nat.eq_zero_of_dvd_of_lt c (thirdDigit v).isLt)))

theorem third_kernel (v : SG.Vector 3) (h : v ∈ thirdDigit.ker) :
    SG.rotation 3 2 (v 1) = v := by
  have z := AddMonoidHom.mem_ker.mp h
  funext i
  fin_cases i
  · exact Subsingleton.elim (α:=Fin 1) _ _
  · rfl
  exact z.symm

theorem third_group {A : Signed.Mat m m} (a : count 1 A=0) (b : 0<count 2 A)
    (c : count 3 A=0) : SG.group A 3 = thirdDigit.ker := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro v ⟨i,t⟩
    change Fin 3 at i
    fin_cases i
    · change (SG.plan 3).allowed A 1 v at t
      simp [Plan.allowed,a] at t
    · change (SG.plan 3).allowed A 2 v at t
      rcases t with ⟨_,x,rfl⟩|⟨_,rfl⟩
      · exact AddMonoidHom.mem_ker.mpr rfl
      change SG.sign 3 2 ∈ thirdDigit.ker
      rw [SG.link,SG.outside 3 (2+2) (by decide),SG.beyond 3 (2+2) (by decide)]
      simp
    change (SG.plan 3).allowed A 3 v at t
    simp [Plan.allowed,c] at t
  intro v h
  exact AddSubgroup.subset_closure ⟨(⟨1,by decide⟩:Fin 3),Or.inl ⟨b,v 1,third_kernel v h⟩⟩

theorem group9 : SG.group (scalar 8 (weight nine)) 2=⊥ := by
  apply Renewal.trivial_group
  intro i
  rw [scalar_count]
  · exact Renewal.zero_count band9 (by omega)
  exact fun n h => beyond 0 (show nine.length ≤ n by change 9 ≤ n;omega)

theorem count10 :
    count 1 (scalar 9 (weight ten)) = 0 ∧
    count 2 (scalar 9 (weight ten)) = 84 ∧
    count 3 (scalar 9 (weight ten)) = 0 := by
  have l (n : ℕ) (h : 9 < n) : weight ten (n+1) = 0 := beyond 0 (show ten.length ≤ n by
    change 10 ≤ n
    omega)
  simp only [scalar_count l]
  exact short10

theorem group10 : SG.group (scalar 9 (weight ten)) 3 = thirdDigit.ker :=
  third_group count10.1 (by rw [count10.2.1];decide) count10.2.2

theorem tail10 : SG.Tail (scalar 9 (weight ten)) 3 := by
  intro d _ h
  rw [scalar_count]
  · exact band10.2 d h
  exact fun n t => beyond 0 (show ten.length ≤ n by change 10 ≤ n;omega)

end WilliamsSSE.Paper.SmallGraphs
end

