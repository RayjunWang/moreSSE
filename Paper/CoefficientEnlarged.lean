import Paper.CoefficientValuation

/-! # Lifting the terminal relation and clearing entries from left to right -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}
open Residues
variable {v w : SG.Vector N}
open scoped Fin.CommRing Fin.NatCast

theorem lift_enlarged (h : 0 < N) (b : 0 < M) (e : M ≤ N) (a : 0 < q) :
    enlarged b q ≤ (enlarged h q).map (SG.project e) := by
  apply sup_le
  · apply all_vanish a
    intro i
    refine ⟨digit h (relator N q i) (tau N),?_,?_⟩
    · exact (show vanish h q ≤ enlarged h q from le_sup_left)
        (zero_price h (dvd_mul_right _ _))
    rw [Residues.drop (tau_good h _) b,relator,map_mul,map_natCast,map_pow,downgrade_tau]
    rfl
  rintro v ⟨w,rfl⟩
  obtain ⟨u,rfl⟩ := extend e w
  exact ⟨q • u,(show multiples _ q ≤ enlarged h q from le_sup_right)
    (mul_member _ _ _),map_nsmul ..⟩

theorem terminal (i : Fin N) (a : 0 < q) (v : SG.Vector N)
    (b : v ∈ multiples N (dropPrimes q)) (e : Starts i.val v) :
    SG.project i.isLt v ∈ enlarged (Nat.succ_pos i.val) q := by
  obtain ⟨w,rfl⟩ := b
  have y := (enlarged (Nat.succ_pos i.val) q).nsmul_mem (last_price i.val a) (w i).val
  convert y using 1
  funext j
  by_cases k : j.val=i.val
  · have p : j=last i.val := Fin.ext k
    subst j
    change (dropPrimes q • w) i = _
    rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,axis_here,nsmul_eq_mul,nsmul_eq_mul,
      nsmul_eq_mul,mul_one,Fin.cast_val_eq_self,mul_comm]
  have t : j.val < i.val := by omega
  exact (e (Fin.castLE i.isLt j) t).trans
    (((starts_axis _).smul _ |>.smul _) j t).symm

theorem enlarged_at (h : 0 < N) (a : 0 < q) (k : ℕ) (le : k ≤ N)
    (v : SG.Vector N) (e : Starts k v) (b : v ∈ multiples N (dropPrimes q)) :
    v ∈ enlarged h q := by
  by_cases t : k=N
  · subst k;rw [e.full];exact AddSubgroup.zero_mem _
  have lt : k < N := by omega
  obtain ⟨x,hx,j⟩ := lift_enlarged h (Nat.succ_pos k) lt a (terminal ⟨k,lt⟩ a v b e)
  have u : Starts (k+1) (v-x) := by
    intro i w
    rw [Pi.sub_apply,sub_eq_zero]
    exact congrFun j.symm (⟨i.val,w⟩ : Fin (k+1))
  have r := enlarged_at h a (k+1) lt _ u ((multiples N _).sub_mem b (weaker h a hx))
  simpa only [sub_add_cancel] using (enlarged h q).add_mem r hx
termination_by N-k
decreasing_by omega

theorem enlarged_eq (h : 0 < N) (a : 0 < q) : enlarged h q = multiples N (dropPrimes q) :=
  le_antisymm (weaker h a) (fun v => enlarged_at h a 0 (by omega) v (fun _ u => by omega))

end WilliamsSSE.Paper.Coefficients
end
