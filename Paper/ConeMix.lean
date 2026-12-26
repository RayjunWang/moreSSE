import Paper.ConeWeight

/-! # Explicit finite coordinate boxes and nonnegative combinations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cone
open Finset
open scoped Classical
variable {I J K : Type} [Fintype I] {n m b c k d : ℕ}
  {x y z : I → ℕ} {w : I → ℤ}

variable [Fintype J]

def mix (v : J → I → ℕ) (a : J → ℕ) : I → ℕ := fun i => ∑ j, a j * v j i

omit [Fintype I] in
theorem mix_add (v : J → I → ℕ) (a b : J → ℕ) :
    mix v (a+b) = mix v a + mix v b := by
  ext i
  simp [mix,add_mul,sum_add_distrib]

omit [Fintype I] in
theorem mix_zero (v : J → I → ℕ) : mix v 0 = 0 := by
  ext i
  simp [mix]

omit [Fintype I] in
theorem mix_unit (v : J → I → ℕ) (j : J) : mix v (unitAt j 1) = v j := by
  ext i
  simp [mix,unitAt,ite_mul]

theorem value_mix (w : I → ℤ) (v : J → I → ℕ) (a : J → ℕ) :
    value w (mix v a) = value (fun j => value w (v j)) a := by
  simp only [value,mix,Nat.cast_sum,Nat.cast_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem value_bound (p : Bound w b) (u : Limit x c) (h : Fintype.card I ≤ m) :
    |value w x| ≤ (m:ℤ)*(b*c) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have a : ∑ i, |w i*(x i:ℤ)| ≤ ∑ _i : I, (b:ℤ)*c := by
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (x i:ℤ))]
    exact mul_le_mul (p i) (by exact_mod_cast u i) (by positivity) (by positivity)
  apply a.trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

omit [Fintype I] in
theorem mix_limit {v : J → I → ℕ} {a : J → ℕ}
    (u : ∀ j, Limit (v j) c) (p : Limit a b) (h : Fintype.card J ≤ n) :
    Limit (mix v a) (n*(b*c)) := by
  intro i
  have t := sum_le_sum (s:=univ) (fun j _ => Nat.mul_le_mul (p j) (u j i))
  simp only [sum_const,card_univ,smul_eq_mul] at t
  exact t.trans (Nat.mul_le_mul_right _ h)

abbrev Piece (P : (I → ℕ) → Prop) (c : ℕ) :=
  {z : I → Fin (c+1) // P fun i => (z i).val}

variable {P : (I → ℕ) → Prop}

def read (z : Piece P c) : I → ℕ := fun i => (z.val i).val

omit [Fintype I] in
theorem fits (z : Piece P c) : Limit (read z) c := fun i => Nat.le_of_lt_succ (z.val i).isLt

omit [Fintype I] in
theorem ok (z : Piece P c) : P (read z) := z.property

theorem size (h : Fintype.card I ≤ m) : Fintype.card (Piece P c) ≤ (c+1)^m := by
  have r := Fintype.card_le_of_injective (Subtype.val : Piece P c → I → Fin (c+1))
    Subtype.val_injective
  rw [Fintype.card_fun,Fintype.card_fin] at r
  exact r.trans (Nat.pow_le_pow_right (Nat.succ_pos _) h)

def Made (P : (I → ℕ) → Prop) (c : ℕ) (x : I → ℕ) :=
  ∃ a : Piece P c → ℕ, mix read a = x

theorem basic (h : P x) (p : Limit x c) : Made P c x :=
  ⟨_,mix_unit read (⟨fun i => ⟨x i,Nat.lt_succ_of_le (p i)⟩,h⟩ : Piece P c)⟩

theorem made_zero : Made P c 0 := ⟨_,mix_zero _⟩

theorem Made.add (h : Made P c x) (k : Made P c y) : Made P c (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨_,mix_add _ a b⟩

end WilliamsSSE.Paper.Cone
end
