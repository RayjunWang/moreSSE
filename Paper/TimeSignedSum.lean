import Paper.TimeProductRange

/-! # Finite integer sums, products and powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

variable {r s t : X → ℤ} {S : X → Prop}
open Finset
variable {u : X → ℕ → ℤ}

def StreamZ (Γ : View X) (a : X → ℕ) (u : X → ℕ → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : Y → ℕ},
    Can Δ i → (∀ y, i y < a (v y)) → Signed Δ (fun y => u (v y) (i y))

theorem StreamZ.sum (p : Brief Γ a) (h : StreamZ Γ a u) :
    Signed Γ fun x => ∑ j ∈ range (a x), u x j := by
  have v : Scan Γ a (fun x j => (u x j).toNat) := by
    intro Y Δ w i t d; exact (h w t d).pos
  have q : Scan Γ a (fun x j => (-u x j).toNat) := by
    intro Y Δ w i t d; exact (h w t d).neg
  refine Signed.difference (p.sum (u:=fun x j => (u x j).toNat) v) (p.sum (u:=fun x j => (-u x j).toNat) q) fun x => ?_
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => split_int (u x i)

theorem Can.parity (p : Can Γ a) : Signed Γ fun x => (-1:ℤ)^a x := by
  refine (Signed.choose ((p.mod (.lit 2)).zero) (.lit 1) (.lit (-1))).congr ?_
  intro x
  have s : (-1:ℤ)^(a x) = (-1:ℤ)^(a x%2) := by
    conv => lhs; rw [← Nat.mod_add_div (a x) 2,pow_add,pow_mul]
    simp
  rw [s]
  by_cases h : a x%2=0
  · simp [h]
  · simp [show a x%2=1 by omega]

theorem int_factor (z : ℤ) : (-1:ℤ)^bit (z<0)*z.natAbs = z := by
  by_cases h : z<0
  · rw [bit_yes h,pow_one,neg_one_mul];omega
  · rw [bit_no h,pow_zero,one_mul];omega

theorem StreamZ.product (p : Brief Γ a) (h : StreamZ Γ a u) :
    Signed Γ fun x => ∏ j ∈ range (a x), u x j := by
  have w : Scan Γ a (fun x i => bit (u x i<0)) := by
    intro Y Δ v i k d; exact ((h v k d).lt (.lit 0)).can
  have z : Scan Γ a (fun x i => (u x i).natAbs) := by
    intro Y Δ v i k d; exact (h v k d).abs
  refine ((p.sum (u:=fun x i => bit (u x i<0)) (fun v _ k d => w v k d)).parity.mul (Signed.natural (p.product (u:=fun x i => (u x i).natAbs) z))).congr ?_
  intro x
  rw [Nat.cast_prod,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact prod_congr rfl fun i _ => int_factor (u x i)

theorem Signed.pow (p : Signed Γ r) (q : Brief Γ a) : Signed Γ fun x => r x^a x := by
  have h : StreamZ Γ a (fun x _ => r x) := by
    intro Y Δ v _ _ _
    exact p.pull v
  exact (h.product q).congr fun _ => by simp


theorem Signed.sumFin {u : ∀ x, Fin (n x) → ℤ} (p : Brief Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Signed Δ (fun y => u (v y) (k y))) : Signed Γ (fun x => ∑ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 0
  have s : StreamZ Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (s.sum p).congr fun _ => (sum_fin_eq_sum_range _).symm

theorem Signed.prodFin {u : ∀ x, Fin (n x) → ℤ} (p : Brief Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {k : ∀ y, Fin (n (v y))},
      Index Δ k → Signed Δ (fun y => u (v y) (k y))) : Signed Γ (fun x => ∏ i, u x i) := by
  let a (x : X) (j : ℕ) := if d : j < n x then u x ⟨j,d⟩ else 1
  have s : StreamZ Γ n a := by
    intro Y Δ v i k t
    exact (h v (k:=fun y => ⟨i y,t y⟩) k).congr fun y => by unfold a;rw [dif_pos (t y)]
  exact (s.product p).congr fun _ => (prod_fin_eq_prod_range _).symm

end WilliamsSSE.Paper.Fast
end
