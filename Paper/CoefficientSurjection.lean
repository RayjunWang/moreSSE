import Paper.CoefficientLower

/-! # Every relative class lifts through coefficient reduction -/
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

def RelativeMod (h : 0 < N) (z : St (ModRing N q)) :=
  project z=1 ∧ push (lower q (show 1 ≤ N from h)) z=1

theorem reduce_relative (q : ℕ) {z : St (RingAt N)}
    (v : Relative (aug h) z) : RelativeMod h (push (modOut N q) z) :=
  ⟨push_kernel _ (onto_mod N q) v.1,by rw [commute_lower,level_one v,map_one]⟩

theorem lift (h : 0 < N) {z : St (ModRing N q)} (v : RelativeMod h z) :
    ∃ u : St (RingAt N), Relative (aug h) u ∧ push (modOut N q) u=z := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      have u := v.2
      rw [lower_id,push_id,MonoidHom.id_apply] at u
      exact ⟨1,⟨map_one _,map_one _⟩,by rw [map_one,u]⟩
    have pos := Nat.pos_of_ne_zero e
    let φ := lower q (Nat.le_succ n)
    have prev : RelativeMod pos (push φ z) := by
      refine ⟨push_kernel φ (onto_lower q (Nat.le_succ n)) v.1,?_⟩
      unfold φ
      rw [pushed,lower_comp]
      exact v.2
    obtain ⟨y,rel,eq⟩ := ih pos prev
    obtain ⟨x,good,hx⟩ := lift_integral pos (Nat.le_succ n) rel
    have g : push φ (z*(push (modOut _ q) x)⁻¹)=1 := by
      unfold φ
      rw [map_mul,map_inv,commute_lower,hx,eq]
      exact mul_inv_cancel _
    have b : project (z*(push (modOut _ q) x)⁻¹)=1 := by
      rw [map_mul,map_inv,v.1,(reduce_relative q good).1,inv_one,one_mul]
    obtain ⟨k,hk⟩ := layer (truncation_data n pos) (onto_mod _ _) (onto_lower q (Nat.le_succ n))
      (lower_ker q n) g b
    change push (modOut _ q) (generator n)^k = _ at hk
    refine ⟨generator n ^ k * x,⟨?_,?_⟩,?_⟩
    · rw [map_mul,map_zpow,(g_relative n).1,one_zpow,good.1,one_mul]
    · rw [map_mul,map_zpow,(g_relative n).2,one_zpow,good.2,one_mul]
    rw [map_mul,map_zpow,hk,inv_mul_cancel_right]

end WilliamsSSE.Paper.Coefficients
end
