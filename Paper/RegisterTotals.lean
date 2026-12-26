import Paper.RegisterFin

/-! # Sums and products over dependent finite types -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {i j : ∀ x, Fin (n x)}

theorem Can.sumFin {u : ∀ x, Fin (n x) → ℕ} (p : Can Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Can Δ (fun y => u (v y) (k y))) : Can Γ (fun x => ∑ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 0
  have s : Scan Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (p.sum (u:=a) s).congr fun _ => (sum_fin_eq_sum_range _).symm

theorem Read.sumFin {u : ∀ x, Fin (n x) → ℕ} (p : Can Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Read Δ (fun y => u (v y) (k y))) : Read Γ (fun x => ∑ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 0
  have s : Stream Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (s.sum p).congr fun _ => (sum_fin_eq_sum_range _).symm

theorem Read.prodFin {u : ∀ x, Fin (n x) → ℕ} (p : Can Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Read Δ (fun y => u (v y) (k y))) : Read Γ (fun x => ∏ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 1
  have s : Stream Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (s.product p).congr fun _ => (prod_fin_eq_prod_range _).symm

theorem Signed.sumFin {u : ∀ x, Fin (n x) → ℤ} (p : Can Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Signed Δ (fun y => u (v y) (k y))) : Signed Γ (fun x => ∑ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 0
  have s : StreamZ Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (s.sum p).congr fun _ => (sum_fin_eq_sum_range _).symm

theorem Signed.prodFin {u : ∀ x, Fin (n x) → ℤ} (p : Can Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Signed Δ (fun y => u (v y) (k y))) : Signed Γ (fun x => ∏ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 1
  have s : StreamZ Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (s.product p).congr fun _ => (prod_fin_eq_prod_range _).symm

end WilliamsSSE.Paper.Machine
end
