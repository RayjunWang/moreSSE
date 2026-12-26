import Paper.ReadableLog

/-! # Padding and splitting a product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

def chunk (v : ℕ → ℕ) (l k : ℕ) := ∏ j ∈ range (2^l), v (k+j)

theorem chunk_zero (v : ℕ → ℕ) (k : ℕ) : chunk v 0 k=v k := by simp [chunk]

theorem chunk_next (v : ℕ → ℕ) (l k : ℕ) :
    chunk v (l+1) k = chunk v l k * chunk v l (k+2^l) := by
  simp only [chunk,pow_succ,mul_two,prod_range_add,add_assoc]

theorem chunk_limit {v : ℕ → ℕ} {l d k r : ℕ} (h : l ≤ d)
    (s : ∀ j, v j ≤ 2^r) : chunk v l k < 2^(r*2^d+1) := by
  have e (m : ℕ) : (∏ j ∈ range m, v (k+j)) ≤ 2^(r*m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ,mul_add,mul_one,pow_add];exact Nat.mul_le_mul ih (s _)
  apply (e _).trans_lt
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)))

def ones (n : ℕ) (v : ℕ → ℕ) (i : ℕ) := if i<n then v i else 1

theorem padded (n : ℕ) (v : ℕ → ℕ) :
    chunk (ones n v) (levels n) 0 = ∏ i ∈ range n, v i := by
  simp only [chunk,zero_add]
  rw [← prod_subset (s₁:=range n) (s₂:=range (2^levels n))
    (f:=ones n v) (range_mono (level_low n).le)
    (fun _ _ r => if_neg (mt mem_range.mpr r))]
  exact prod_congr rfl fun _ r => if_pos (mem_range.mp r)

theorem Stream.pad (h : Stream Γ a u) (p : Can Γ a) (t : Can Γ i) :
    Read Γ (fun x => ones (a x) (u x) (i x)) := by
  apply (t.lt p).read_branch
  · let w := Query.incl Γ fun x => i x < a x
    exact (h w (t.pull w) (fun y => y.property)).congr fun y => by simp [ones,y.property];rfl
  · exact (Read.lit 1).congr fun y => by simp [ones,y.property]

theorem levels_step {d l : ℕ} (w : 0<l) (q : l ≤ d) :
    2^(l-1) + 2^(l-1) = 2^l ∧ 2^l ≤ (2:ℕ)^d := by
  exact ⟨by rw [← mul_two,← pow_succ,Nat.sub_add_cancel w],
    Nat.pow_le_pow_right (by decide) q⟩

end WilliamsSSE.Paper.Machine
end
