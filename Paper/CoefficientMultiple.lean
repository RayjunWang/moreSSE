import Paper.CoefficientRadical

/-! # Testing scalar divisibility one cyclic coordinate at a time -/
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

def multiples (N b : ℕ) : AddSubgroup (SG.Vector N) where
  carrier := {v | Multiple b v}
  zero_mem' := Multiple.zero _
  add_mem' := fun x y => Multiple.add x y
  neg_mem' := fun x => Multiple.neg x

theorem mul_member (N b : ℕ) (v : SG.Vector N) : b • v ∈ multiples N b := ⟨v,rfl⟩

theorem scalar {M : Type} [AddCommGroup M] {a b : ℕ} {u : M} {H : AddSubgroup M}
    (x : a • u ∈ H) (y : b • u ∈ H) : a.gcd b • u ∈ H := by
  rw [← natCast_zsmul u,Nat.gcd_eq_gcd_ab,add_smul,mul_comm (a:ℤ),mul_comm (b:ℤ),
    mul_smul,mul_smul,natCast_zsmul,natCast_zsmul]
  exact H.add_mem (H.zsmul_mem x _) (H.zsmul_mem y _)

theorem fin_multiple (x : Fin (j+1)) (u : q.gcd (j+1) ∣ x.val) :
    ∃ y : Fin (j+1), x=q • y := by
  let H : AddSubgroup (Fin (j+1)) := (smulAddHom ℕ (Fin (j+1)) q).range
  have u' : q.gcd (j+1) • (1:Fin (j+1)) ∈ H := by
    refine scalar ⟨1,rfl⟩ ?_
    rw [nsmul_eq_mul,Fin.natCast_eq_zero.mpr (dvd_refl (j+1)),zero_mul]
    exact H.zero_mem
  obtain ⟨k,e⟩ := u
  have v := H.nsmul_mem u' k
  rw [← mul_smul,mul_comm k,← e,nsmul_eq_mul,mul_one,Fin.cast_val_eq_self] at v
  obtain ⟨y,hy⟩ := v
  exact ⟨y,hy.symm⟩

theorem test_multiple (v : SG.Vector N) :
    v ∈ multiples N q ↔ ∀ i, q.gcd (i.val+1) ∣ (v i).val := by
  constructor
  · rintro ⟨w,rfl⟩ i
    have a := Nat.gcd_dvd_left q (i.val+1)
    have b := Nat.gcd_dvd_right q (i.val+1)
    rw [Pi.smul_apply,nsmul_eq_mul,Fin.val_mul,Nat.dvd_mod_iff b,Fin.val_natCast]
    exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff b).mpr a) _
  intro h
  choose g hg using fun i => fin_multiple (v i) (h i)
  exact ⟨g,funext hg⟩

theorem inclusion (h : 0 < N) (a : 0 < q) : vanish h q ≤ multiples N (dropPrimes q) := by
  apply all_vanish a
  intro i
  rw [test_multiple]
  intro j
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k pr e
  by_cases z : k=0
  · simp [z]
  have u := raise_prime a pr (Nat.pos_of_ne_zero z) (dvd_trans e (Nat.gcd_dvd_left _ _))
  have t := Residues.divide (tau_good h (relator N q i)) pr.pos (s:=k) (by
    rw [← Nat.cast_pow]
    exact dvd_mul_of_dvd_left (map_dvd (Nat.castRingHom _) u) _)
  exact t.component j (dvd_trans e (Nat.gcd_dvd_right _ _))

end WilliamsSSE.Paper.Coefficients
end
