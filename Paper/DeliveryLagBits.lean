import Paper.DeliveryInputBits
import Paper.CostLag

/-! # Polynomial bounds for variable period and trimming sizes -/
set_option autoImplicit false
namespace WilliamsSSE.Paper
open Machine
variable {ι : Type} {Γ : View ι}

theorem ShortLag.periodBits_short {n : ι → ℕ}
    (h_n : Short Γ n) :
    Short Γ (fun z => ShortLag.periodBits (n z)) := by
  exact (Short.add (Short.mul (Short.add h_n (Short.const 1)) (Short.add h_n (Short.const 1)))
      (Short.add h_n (Short.const 1)))

theorem ShortLag.trimBits_short {n b : ι → ℕ}
    (h_n : Short Γ n) (h_b : Short Γ b) :
    Short Γ (fun z => ShortLag.trimBits (n z) (b z)) := by
  exact (StableOrder.powerBits_short h_n h_b (Short.add (Short.const 1) h_n))

end WilliamsSSE.Paper
