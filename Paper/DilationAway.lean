import Paper.DilationRotation

/-! # The subgroup of elements with order prime to p -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def away (p : ℕ) (G : Type) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | ∃ n : ℕ, p.Coprime n ∧ n • x = 0}
  zero_mem' := ⟨1,Nat.coprime_one_right _,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨n,h,u⟩ ⟨k,t,v⟩
    exact ⟨n*k,h.mul_right t,by rw [smul_add,mul_smul _ _ y,v,smul_zero,add_zero,
      mul_comm,mul_smul,u,smul_zero]⟩
  neg_mem' := by
    rintro x ⟨n,h,u⟩
    exact ⟨n,h,by rw [smul_neg,u,neg_zero]⟩

theorem away_map (f : G →+ H) {x : G} (e : x ∈ away p G) :
    f x ∈ away p H := by
  obtain ⟨n,h,w⟩ := e
  exact ⟨n,h,by rw [← map_nsmul,w,map_zero]⟩

theorem sum_if {G : Type} [AddCommGroup G] (H : AddSubgroup G)
    {X : Type} [LinearOrder X] [Fintype X] {z : G} (e : X ≃ X) (h : z ∈ H) :
    Orbits.sign z e ∈ H := by
  apply H.sum_mem
  intro i _
  apply H.sum_mem
  intro j _
  unfold Orbits.inv
  split
  · exact h
  exact H.zero_mem

theorem away_fin (pp : Nat.Prime p) (x : Fin d) :
    x ∈ away p (Fin d) ↔ ordProj[p] d ∣ x.val := by
  constructor
  · rintro ⟨n,h,u⟩
    have v : d ∣ n*x.val := by
      rw [← Fin.natCast_eq_zero,Nat.cast_mul,Fin.cast_val_eq_self,← nsmul_eq_mul]
      exact u
    exact (h.pow_left _).dvd_of_dvd_mul_left ((Nat.ordProj_dvd d p).trans v)
  intro v
  refine ⟨ordCompl[p] d,Nat.coprime_ordCompl pp (NeZero.ne d),?_⟩
  have h : d ∣ (ordCompl[p] d)*x.val :=
    (Nat.ordProj_mul_ordCompl_eq_self d p).symm.dvd.trans
      ((Nat.mul_dvd_mul v (dvd_refl _)).trans (mul_comm _ _).dvd)
  rw [← Fin.natCast_eq_zero,Nat.cast_mul,Fin.cast_val_eq_self,← nsmul_eq_mul] at h
  exact h

theorem away_rotation (pp : Nat.Prime p) (pc : p ∣ c) (N m d : ℕ)
    [NeZero m] [NeZero d] :
    SG.rotation N d (move c m d).index ∈ away p _ :=
  away_map _ ((away_fin pp _).mpr (rotation pp pc m d))

theorem accumulate (K : AddSubgroup (SG.Vector N))
    (a : ∀ d : ℕ, ∀ [NeZero d], SG.rotation N d (move c m d).index ∈ K)
    (b : ∀ d : ℕ, ∀ [NeZero d], m ∣ d → SG.sign N d ∈ K) :
    (SG.plan N).price (motion c m) ∈ K := by
  apply K.sum_mem
  intro i _
  apply K.add_mem (a _)
  by_cases t : m ∣ i.val+1
  · exact sum_if K _ (b _ t)
  let _ := empty c t
  apply K.sum_mem
  intro x _
  exact isEmptyElim (show Reps c m (i.val+1) from x)

end WilliamsSSE.Paper.Dilation
end
