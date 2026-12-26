import Paper.DeliveryLocalBits
import Paper.CostLag

/-! # Polynomial bounds for variable corner sizes -/
set_option autoImplicit false
namespace WilliamsSSE.Paper
open Machine
variable {ι : Type} {Γ : View ι}

theorem Corner.mulBits_short {s r H B : ι → ℕ}
    (h_s : Short Γ s) (h_r : Short Γ r) (h_H : Short Γ H) (h_B : Short Γ B) :
    Short Γ (fun z => Corner.mulBits (s z) (r z) (H z) (B z)) := by
  exact (Short.add h_s (Short.add h_B (Short.add h_s (Short.add h_H h_r))))

theorem Corner.roomBits_short {s n u v : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_u : Short Γ u) (h_v : Short Γ v) :
    Short Γ (fun z => Corner.roomBits (s z) (n z) (u z) (v z)) := by
  have h_t := (Forms.workBits_short h_s h_u)
  exact (Short.add (Short.add (Short.add (Short.add (Short.add (Short.add (Short.const 1) h_v)
      (Short.const 1)) h_t) (Short.const 1)) (Short.add h_n (Short.add h_t h_v))) (Short.const 1))

theorem Corner.capBits_short {s h u v t : ι → ℕ}
    (h_s : Short Γ s) (h_h : Short Γ h) (h_u : Short Γ u) (h_v : Short Γ v) (h_t : Short Γ t) :
    Short Γ (fun z => Corner.capBits (s z) (h z) (u z) (v z) (t z)) := by
  have h_c := (Short.add h_t (Short.mul (Short.add (Short.add (Short.const 0) (Short.add
      (Short.add (Short.add h_s h_s) h_t) h_u)) (Short.const 1)) h_h))
  exact (Short.add h_s (Corner.mulBits_short h_s h_u (Corner.mulBits_short h_s h_u h_v h_c)
      h_v))

theorem Corner.timeBits_short {s n ℓ : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_ℓ : Short Γ ℓ) :
    Short Γ (fun z => Corner.timeBits (s z) (n z) (ℓ z)) := by
  exact (Short.add h_s (Short.add (Short.add h_n h_ℓ) (Short.add (Short.add (Short.add
      (Short.const 1) (Forms.tupleBits_short h_s h_n h_ℓ)) (Short.const 0)) (Short.const 1))))

theorem Corner.graphBits_short {s n u v a₀ : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_u : Short Γ u) (h_v : Short Γ v) (h_a₀ : Short Γ a₀) :
    Short Γ (fun z => Corner.graphBits (s z) (n z) (u z) (v z) (a₀ z)) := by
  exact (Local.totalBits_short h_s h_n h_a₀ (Forms.capBits_short h_n
      (Corner.roomBits_short h_s h_n h_u h_v)) h_u)

theorem Corner.allowance_short {s n u v a : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_u : Short Γ u) (h_v : Short Γ v) (h_a : Short Γ a) :
    Short Γ (fun z => Corner.allowance (s z) (n z) (u z) (v z) (a z)) := by
  exact (Short.add (Corner.graphBits_short h_s h_n h_u h_v h_a) h_a)

end WilliamsSSE.Paper
