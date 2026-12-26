import Paper.CoefficientTag

/-! # A generating criterion for the full kernel of coefficient reduction -/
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

theorem detected (h : 0 < N) (q : ℕ) (a : 0 < q) (H : AddSubgroup (SG.Vector N))
    (incl : ∀ i, digit h (relator N q i) (tau N) ∈ H)
    (i : ℕ) (le : i ≤ N) (v : SG.Vector N) (e : push (out N q i) (tag h v)=1) :
    v ∈ H := by
  by_cases t : i=N
  · subst i
    rw [tag_injective h ((full_out e).trans (tag_zero h).symm)]
    exact H.zero_mem
  have lt : i < N := by omega
  have u : Relative (aug h) (tag h v) := (encode h v).property
  obtain ⟨k,f⟩ := one_step u lt a e
  let b := digit h (relator N q i) (tau N)
  have r : push (out N q (i+1)) (tag h (v-k•b))=1 := by
    unfold b
    rw [tag_sub,tag_zsmul,map_mul,map_inv,map_zpow,price,f,mul_inv_cancel]
  have w := detected h q a H incl (i+1) lt _ r
  simpa only [b,sub_add_cancel] using H.add_mem w (H.zsmul_mem (incl i) k)
termination_by N-i
decreasing_by omega

def vanish (h : 0 < N) (q : ℕ) : AddSubgroup (SG.Vector N) where
  carrier := {v | push (modOut N q) (tag h v)=1}
  zero_mem' := by simp [tag_zero]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [tag_add,map_mul,ha,hb,mul_one]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [tag_neg,map_inv,ha,inv_one]

theorem all_vanish (a : 0 < q) (H : AddSubgroup (SG.Vector N))
    (incl : ∀ i, digit h (relator N q i) (tau N) ∈ H) : vanish h q ≤ H :=
  fun v e => detected h q a H incl 0 (Nat.zero_le N) v (initial_out e)

end WilliamsSSE.Paper.Coefficients
end
