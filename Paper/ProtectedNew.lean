import Paper.ProtectedCompose

/-! # Choosing a fresh long orbit and excluding every protected phase -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

theorem fresh [Nonempty (Fin m)] (a : Growth.Double A p) (hp : 0 < p)
    (F : Finset (Seq m)) (h : 2*width p k ≤ d)
    (f : d*d + d*F.card < 2^k) :
    ∃ x, OK A x ∧ period x = d ∧ Distinguishes (2*width p k) d x ∧
      ∀ i : Fin d, ∀ z ∈ F, ¬ Same (2*width p k) (shift^[i.val] x) z := by
  have q : p ≤ d := by unfold width at h; nlinarith
  obtain ⟨b,v⟩ := Nat.exists_eq_succ_of_ne_zero (show d/p ≠ 0 from
    (Nat.div_pos q hp).ne')
  have l := Nat.div_mul_le_self d p
  rw [v,Nat.succ_mul] at l
  have u := Nat.lt_mul_div_succ d hp
  rw [v,mul_comm,Nat.succ_mul,Nat.succ_mul] at u
  obtain ⟨C⟩ := code a hp l
  obtain ⟨z,bad⟩ := select hp (by omega) (by omega) (by omega) C F f
  have r := different bad h
  exact ⟨C.feed z,C.legal z,least r (C.closed z) (by omega),r,
    fun i y t => bad (.inr (i,⟨y,t⟩))⟩

end WilliamsSSE.Paper.Protected
end
