import Paper.TimeQuotient

/-! # Products of polynomially many polynomial-bit factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

open Finset
variable {u : X → ℕ → ℕ}

theorem Brief.product (p : Brief Γ a) (h : Scan Γ a u) :
    Can Γ (fun x => ∏ i ∈ range (a x), u x i) := by
  obtain ⟨g,b,c⟩ := h.small p.can
  refine p.can.fold p.short (u:=fun x j => ∏ i ∈ range j, u x i)
    ((Can.lit 1).congr fun _ => by simp) ⟨_,p.short.power (b.add (.const 1)),?_⟩ ?_
  · intro x i t
    calc
      _ ≤ ∏ _j ∈ range i, (g x+1) := by
        apply Finset.prod_le_prod' 
        exact fun j l => (c x j ((mem_range.mp l).trans_le t)).trans (Nat.le_succ _)
      _ = (g x+1)^i := by simp
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) t
  · intro Y Δ v i k t l
    exact (l.mul (h v k t)).congr fun _ => (prod_range_succ ..).symm

theorem Brief.prodFin {u : ∀ x, Fin (n x) → ℕ} (p : Brief Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Can Δ (fun y => u (v y) (k y))) : Can Γ (fun x => ∏ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 1
  have s : Scan Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (p.product s).congr fun _ => (prod_fin_eq_prod_range _).symm

end WilliamsSSE.Paper.Fast
end
