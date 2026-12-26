import Paper.TimeEndpointData

/-! # Modular representatives act identically on every cyclic coordinate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {m l k : X → ℕ} {u w t : ∀ x, RingAt (n x)} {h : ∀ x, 0 < n x}
  {i : ∀ x, Fin (n x)} {P : X → Prop} {z : X → ℤ}
open WilliamsSSE.Paper.Scan (Board recip good_start start through through_succ reward score total
  crossing legal Good good_through)
variable {F : ∀ x, Board (l x) (n x)} {j : ∀ x, Fin (l x)}
  {R : ∀ x, Pivot.Z (m x) (l x)} {S : ∀ x, Pivot.Z (l x) (m x)}
open Transport Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {E : ∀ x, Mat (m x) (m x)} {u₁ u₂ : ∀ x, Fin (m x)}

open scoped Fin.CommRing Fin.NatCast
variable {N L : ℕ}

theorem annihilate (v : SG.Vector N) : (N+1).factorial • v = 0 := by
  funext i
  have u := Nat.dvd_factorial (Nat.succ_pos i.val) (show i.val+1 ≤ N+1 by omega)
  have t : ((N+1).factorial : Fin (i.val+1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_zero_of_dvd u,Fin.val_zero]
  rw [Pi.smul_apply,nsmul_eq_mul,t,zero_mul,Pi.zero_apply]

theorem same_action {a b : ℕ} (v : SG.Vector N)
    (e : (a:ℤ) ≡ b [ZMOD (N+1).factorial]) :
    a • v = b • v := by
  obtain ⟨k,r⟩ := e.dvd
  symm
  apply sub_eq_zero.mp
  rw [← natCast_zsmul,← natCast_zsmul v a,← sub_smul,r,mul_comm,mul_smul,
    natCast_zsmul,annihilate,smul_zero]

theorem multiplicity_mod (E : Mat L L) (j : Fin L) (i : Fin N) :
    (approximation (pivotData N E j) i:ℤ) ≡
      (multiplicity N E j (i.val+1):ℤ) [ZMOD (N+1).factorial] := by
  rw [Transport.multiplicity.eq_2,dif_pos i.isLt,Int.toNat_of_nonneg (exponent_nonneg _ _ _)]
  exact approximation_mod _ _

theorem icc_one_sum {G : Type} [AddCommMonoid G] (N : ℕ) (f : ℕ → G) :
    ∑ i ∈ Icc 1 N, f i = ∑ i : Fin N, f (i.val+1) := by
  symm
  refine Finset.sum_bij (fun i _ => i.val+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _;rw [mem_Icc];omega
  · intro i _ j _ e;ext;omega
  · intro i e
    rw [mem_Icc] at e
    exact ⟨⟨i-1,by omega⟩,mem_univ _,by dsimp;omega⟩

theorem pair_formula (h : 0 < N) (E : Mat L L) (i j : Fin L) :
    pairSum h (multiplicity N E i) (multiplicity N E j) =
      ∑ a : Fin N, ∑ b : Fin N, if b.val+1 < a.val+1 then
        (approximation (pivotData N E i) a * approximation (pivotData N E j) b) •
          (Sorting.torus h).pair (a.val+1) (b.val+1) else 0 := by
  simp only [pairSum,icc_one_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  split
  · symm
    apply same_action
    rw [Nat.cast_mul,Nat.cast_mul]
    exact (multiplicity_mod E i a).mul (multiplicity_mod E j b)
  · rfl

end WilliamsSSE.Paper.Fast
end
