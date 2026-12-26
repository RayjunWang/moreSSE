import Paper.DeliveryCornersBits
import Paper.CostLag

/-! # Polynomial bounds for variable order sizes -/
set_option autoImplicit false
namespace WilliamsSSE.Paper
open Machine
variable {ι : Type} {Γ : View ι}

theorem Elimination.sizeBits_short {n r h t w : ι → ℕ}
    (h_n : Short Γ n) (h_r : Short Γ r) (h_h : Short Γ h) (h_t : Short Γ t) (h_w : Short Γ w) :
    Short Γ (fun z => Elimination.sizeBits (n z) (r z) (h z) (t z) (w z)) := by
  exact (Short.add h_n (Short.add h_r (Short.add (Short.add h_t h_w) h_h)))

theorem StableOrder.mulBits_short {s a b : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) (h_b : Short Γ b) :
    Short Γ (fun z => StableOrder.mulBits (s z) (a z) (b z)) := by
  exact (Short.add h_s (Short.add h_a h_b))

theorem StableOrder.powerBits_short {s a k : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) (h_k : Short Γ k) :
    Short Γ (fun z => StableOrder.powerBits (s z) (a z) (k z)) := by
  exact (Short.mul (Short.add (Short.add (Short.add h_s h_a) (Short.const 0)) (Short.const 1))
      h_k)

theorem StableOrder.testsBits_short {s u : ι → ℕ}
    (h_s : Short Γ s) (h_u : Short Γ u) :
    Short Γ (fun z => StableOrder.testsBits (s z) (u z)) := by
  exact (Short.add (Short.add (Short.add (Short.add (Short.add h_s h_u) (Short.add h_s h_u))
      (Short.const 1)) (Short.const 0)) (Short.const 1))

theorem StableOrder.coeffBits_short {s r u : ι → ℕ}
    (h_s : Short Γ s) (h_r : Short Γ r) (h_u : Short Γ u) :
    Short Γ (fun z => StableOrder.coeffBits (s z) (r z) (u z)) := by
  exact (Short.add (Short.add (Short.const 1) (Short.mul (Forms.gridBits_short h_s h_r) h_s))
      h_u)

theorem StableOrder.sensorBits_short {s h : ι → ℕ}
    (h_s : Short Γ s) (h_h : Short Γ h) :
    Short Γ (fun z => StableOrder.sensorBits (s z) (h z)) := by
  exact (Short.add h_s (Forms.traceBits_short h_s h_h))

theorem Elimination.costBits_short {n r m h d t : ι → ℕ}
    (h_n : Short Γ n) (h_r : Short Γ r) (h_m : Short Γ m) (h_h : Short Γ h) (h_d : Short Γ d) (h_t : Short Γ
      t) :
    Short Γ (fun z => Elimination.costBits (n z) (r z) (m z) (h z) (d z) (t z)) := by
  exact (Short.add (Short.add (Short.add h_d h_h) (Elimination.sizeBits_short h_n h_r h_h h_t
      (Short.add h_m h_h))) (Short.const 1))

theorem StableOrder.minorBits_short {s a : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) :
    Short Γ (fun z => StableOrder.minorBits (s z) (a z)) := by
  have h_n := (Short.add (Short.mul h_s h_s) (Short.const 1))
  exact (Short.mul (Short.add h_s (StableOrder.powerBits_short h_s h_a (Short.add (Short.add
      h_n h_n) (Short.const 1)))) h_s)

theorem StableOrder.inverseBits_short {s a : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) :
    Short Γ (fun z => StableOrder.inverseBits (s z) (a z)) := by
  have h_n := (Short.add (Short.mul h_s h_s) (Short.const 1))
  have h_w := (Pivot.inverseBits_short h_s (StableOrder.powerBits_short h_s h_a (Short.add
      (Short.add h_n h_n) (Short.const 1))))
  exact (StableOrder.mulBits_short h_s (StableOrder.mulBits_short h_s
      (StableOrder.powerBits_short h_s h_a h_n) h_w) (StableOrder.powerBits_short h_s h_a
      h_n))

theorem StableOrder.qBasisBits_short {s n h : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_h : Short Γ h) :
    Short Γ (fun z => StableOrder.qBasisBits (s z) (n z) (h z)) := by
  exact (Short.add h_n (StableOrder.sensorBits_short h_s h_h))

theorem Elimination.smallBits_short {n r m h : ι → ℕ}
    (h_n : Short Γ n) (h_r : Short Γ r) (h_m : Short Γ m) (h_h : Short Γ h) :
    Short Γ (fun z => Elimination.smallBits (n z) (r z) (m z) (h z)) := by
  exact (Elimination.costBits_short h_n h_r h_m h_h (Short.mul (Short.add h_r (Short.add h_m
      h_h)) h_r) (Pivot.inverseBits_short h_r (Short.add h_m h_h)))

theorem StableOrder.projectionBits_short {s a : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) :
    Short Γ (fun z => StableOrder.projectionBits (s z) (a z)) := by
  exact (StableOrder.mulBits_short h_s h_a (StableOrder.inverseBits_short h_s h_a))

theorem StableOrder.imageBits_short {s n h b : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_h : Short Γ h) (h_b : Short Γ b) :
    Short Γ (fun z => StableOrder.imageBits (s z) (n z) (h z) (b z)) := by
  exact (StableOrder.coeffBits_short h_n (StableOrder.qBasisBits_short h_s h_n h_h)
      (Short.add (StableOrder.sensorBits_short h_s h_h) h_b))

theorem Elimination.liftBits_short {n r m h w : ι → ℕ}
    (h_n : Short Γ n) (h_r : Short Γ r) (h_m : Short Γ m) (h_h : Short Γ h) (h_w : Short Γ w) :
    Short Γ (fun z => Elimination.liftBits (n z) (r z) (m z) (h z) (w z)) := by
  exact (Short.add (Short.add (Short.add h_n (Elimination.smallBits_short h_n h_r h_m h_h))
      (Elimination.sizeBits_short h_n h_r h_h (Pivot.inverseBits_short h_r (Short.add h_m
      h_h)) h_w)) (Short.const 1))

theorem StableOrder.coverBits_short {s h : ι → ℕ}
    (h_s : Short Γ s) (h_h : Short Γ h) :
    Short Γ (fun z => StableOrder.coverBits (s z) (h z)) := by
  exact (Elimination.smallBits_short h_s h_s (StableOrder.sensorBits_short h_s h_h)
      (Short.const 0))

theorem StableOrder.orderBits_short {s u : ι → ℕ}
    (h_s : Short Γ s) (h_u : Short Γ u) :
    Short Γ (fun z => StableOrder.orderBits (s z) (u z)) := by
  exact (Elimination.smallBits_short (Short.mul h_s h_s) (Short.add (Short.mul h_s h_s)
      (Short.mul h_s h_s)) (StableOrder.testsBits_short h_s h_u) (Short.const 0))

theorem StableOrder.sectionBits_short {s n h : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_h : Short Γ h) :
    Short Γ (fun z => StableOrder.sectionBits (s z) (n z) (h z)) := by
  exact (Elimination.liftBits_short h_s h_s (StableOrder.sensorBits_short h_s h_h)
      (Short.const 0) (StableOrder.qBasisBits_short h_s h_n h_h))

theorem StableOrder.basisBits_short {s m u : ι → ℕ}
    (h_s : Short Γ s) (h_m : Short Γ m) (h_u : Short Γ u) :
    Short Γ (fun z => StableOrder.basisBits (s z) (m z) (u z)) := by
  exact (Short.add h_m (Short.add (StableOrder.minorBits_short h_s h_u)
      (StableOrder.orderBits_short h_s h_u)))

theorem StableOrder.qTableBits_short {s n h : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_h : Short Γ h) :
    Short Γ (fun z => StableOrder.qTableBits (s z) (n z) (h z)) := by
  exact (StableOrder.imageBits_short h_s h_n h_h (Corner.mulBits_short h_s h_h
      (StableOrder.sectionBits_short h_s h_n h_h) (StableOrder.sectionBits_short h_s h_n
      h_h)))

theorem StableOrder.tableBits_short {s m u : ι → ℕ}
    (h_s : Short Γ s) (h_m : Short Γ m) (h_u : Short Γ u) :
    Short Γ (fun z => StableOrder.tableBits (s z) (m z) (u z)) := by
  exact (StableOrder.coeffBits_short h_m (StableOrder.basisBits_short h_s h_m h_u)
      (StableOrder.mulBits_short h_s (StableOrder.basisBits_short h_s h_m h_u)
      (StableOrder.basisBits_short h_s h_m h_u)))

theorem StableOrder.idBits_short {s m u : ι → ℕ}
    (h_s : Short Γ s) (h_m : Short Γ m) (h_u : Short Γ u) :
    Short Γ (fun z => StableOrder.idBits (s z) (m z) (u z)) := by
  exact (StableOrder.coeffBits_short h_m (StableOrder.basisBits_short h_s h_m h_u)
      (StableOrder.mulBits_short h_s (StableOrder.projectionBits_short h_s h_u) (Short.const
      0)))

end WilliamsSSE.Paper
