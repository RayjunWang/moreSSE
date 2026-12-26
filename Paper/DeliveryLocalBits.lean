import Paper.DeliveryLifts
import Paper.CostLag

/-! # Polynomial bounds for variable comparison and graph sizes -/
set_option autoImplicit false
namespace WilliamsSSE.Paper
open Machine
variable {ι : Type} {Γ : View ι}

theorem Machine.Short.cutoff {g : ι → ℕ} (p : Short Γ g) :
    Short Γ (fun x => SG.cutoffAt (g x)) :=
  ((Short.const 32).mul p).mul p

theorem Forms.workBits_short {s a : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) :
    Short Γ (fun z => Forms.workBits (s z) (a z)) := by
  exact (Short.add (Short.add (Short.const 0) (Short.add h_s h_a)) (Short.const 1))

theorem Forms.gridBits_short {s a : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) :
    Short Γ (fun z => Forms.gridBits (s z) (a z)) := by
  exact (Short.add (Short.add (Short.add (Short.add (Short.const 1) h_s) h_a) (Short.const 1))
      (Short.const 1))

theorem Forms.traceBits_short {s a : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) :
    Short Γ (fun z => Forms.traceBits (s z) (a z)) := by
  exact (Short.add h_s (Short.add h_s (Short.add h_a h_a)))

theorem Forms.sizeBits_short {n r t : ι → ℕ}
    (h_n : Short Γ n) (h_r : Short Γ r) (h_t : Short Γ t) :
    Short Γ (fun z => Forms.sizeBits (n z) (r z) (t z)) := by
  exact (Short.add (Short.add h_r (Short.add (Short.add h_n (Short.const 1)) (Short.add
      (Short.mul (Short.mul (Short.add (Short.const 3) h_r) (Short.const 2)) h_n) h_t)))
      (Short.const 1))

theorem Pivot.inverseBits_short {m t : ι → ℕ}
    (h_m : Short Γ m) (h_t : Short Γ t) :
    Short Γ (fun z => Pivot.inverseBits (m z) (t z)) := by
  exact (Short.add h_m (Short.add h_m (Short.mul (Short.add h_m h_t) h_m)))

theorem Forms.digitBits_short {a : ι → ℕ}
    (h_a : Short Γ a) :
    Short Γ (fun z => Forms.digitBits (a z)) := by
  exact (Short.add (Short.add (Short.add (Short.const 1) h_a) (Short.const 0)) (Short.const 1))

theorem Comparisons.length_short {u : ι → ℕ}
    (h_u : Short Γ u) :
    Short Γ (fun z => Comparisons.length (u z)) := by
  exact (Short.add (Short.add (Short.mul h_u h_u) (Short.mul h_u h_u)) (Short.const 1))

theorem Forms.capBits_short {n a : ι → ℕ}
    (h_n : Short Γ n) (h_a : Short Γ a) :
    Short Γ (fun z => Forms.capBits (n z) (a z)) := by
  exact (Short.add (Short.add (Short.const 1) (Short.mul (Forms.gridBits_short h_n h_a) h_n))
      (Short.add h_a h_a))

theorem Forms.dualBits_short {s a : ι → ℕ}
    (h_s : Short Γ s) (h_a : Short Γ a) :
    Short Γ (fun z => Forms.dualBits (s z) (a z)) := by
  exact (Short.add (Short.const 1) (Short.mul (Forms.gridBits_short h_s
      (Forms.traceBits_short h_s h_a)) h_s))

theorem Forms.tupleBits_short {s n a : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_a : Short Γ a) :
    Short Γ (fun z => Forms.tupleBits (s z) (n z) (a z)) := by
  exact (Short.mul (Forms.digitBits_short h_a) (Short.mul (Short.mul h_n h_n) (Short.add h_s
      (Short.const 1))))

theorem Comparisons.degree_short {u : ι → ℕ}
    (h_u : Short Γ u) :
    Short Γ (fun z => Comparisons.degree (u z)) := by
  exact (Short.cutoff (Comparisons.length_short h_u))

theorem Local.transitionBits_short {n r t : ι → ℕ}
    (h_n : Short Γ n) (h_r : Short Γ r) (h_t : Short Γ t) :
    Short Γ (fun z => Local.transitionBits (n z) (r z) (t z)) := by
  exact (Forms.capBits_short h_n (Forms.sizeBits_short h_n h_r h_t))

theorem Forms.limitBits_short {s n a : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_a : Short Γ a) :
    Short Γ (fun z => Forms.limitBits (s z) (n z) (a z)) := by
  have h_c := (Forms.workBits_short h_s h_a)
  exact (Short.add (Short.add (Short.add (Short.add (Short.add (Short.add (Short.const 1) h_n)
      (Short.const 1)) h_c) (Short.const 1)) (Short.add (Short.add (Short.add h_s h_s)
      (Forms.dualBits_short h_s h_a)) (Short.add h_c (Short.add (Short.mul (Short.const 2)
      h_n) h_c)))) (Short.const 1))

theorem Comparisons.stateBits_short {u : ι → ℕ}
    (h_u : Short Γ u) :
    Short Γ (fun z => Comparisons.stateBits (u z)) := by
  exact (Short.add h_u (Short.add (Short.mul h_u h_u) (Short.mul (Short.mul (Short.add
      (Short.add (Comparisons.degree_short h_u) (Short.const 0)) (Short.const 1))
      (Comparisons.degree_short h_u)) h_u)))

theorem Local.roomBits_short {n r a : ι → ℕ}
    (h_n : Short Γ n) (h_r : Short Γ r) (h_a : Short Γ a) :
    Short Γ (fun z => Local.roomBits (n z) (r z) (a z)) := by
  have h_f := (Local.transitionBits_short h_n h_r (Short.const 1))
  exact (Short.add (Short.add (Short.add (Short.add (Short.add (Short.add (Short.add (Short.add
      h_r (Short.const 1)) (Short.const 1)) h_a) (Short.const 1)) h_f) (Short.const 1)) (Short.add
      h_n (Short.add h_a h_f))) (Short.const 1))

theorem Local.envelopeBits_short {n r a b : ι → ℕ}
    (h_n : Short Γ n) (h_r : Short Γ r) (h_a : Short Γ a) (h_b : Short Γ b) :
    Short Γ (fun z => Local.envelopeBits (n z) (r z) (a z) (b z)) := by
  exact (Short.add (Short.add (Short.add (Short.add (Short.add (Short.add (Short.const 1) h_b)
      (Short.const 1)) (Local.transitionBits_short h_n h_r (Short.const 1))) (Short.const 1))
      (Forms.capBits_short h_n (Local.roomBits_short h_n h_r h_a))) (Short.const 1))

theorem Local.totalBits_short {s n a b c : ι → ℕ}
    (h_s : Short Γ s) (h_n : Short Γ n) (h_a : Short Γ a) (h_b : Short Γ b) (h_c : Short Γ c) :
    Short Γ (fun z => Local.totalBits (s z) (n z) (a z) (b z) (c z)) := by
  have h_r := (Forms.limitBits_short h_s h_n h_c)
  have h_e := (Local.envelopeBits_short h_n h_r h_a h_b)
  exact (Short.add (Short.add h_e (Local.transitionBits_short h_n h_r h_e)) (Short.const 1))

end WilliamsSSE.Paper
