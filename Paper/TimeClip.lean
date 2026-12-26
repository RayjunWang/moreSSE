import Paper.TimeExpansion

/-! # Polynomial bit bounds for modular matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {m l k : X → ℕ} {u w t : ∀ x, RingAt (n x)} {h : ∀ x, 0 < n x}
  {i : ∀ x, Fin (n x)} {P : X → Prop} {z : X → ℤ}

def clip {K L : ℕ} (r : ℕ) (A : Matrix (Fin K) (Fin L) ℤ) :=
  A.map (fun z => z % (r:ℤ))

theorem clip_apply {K L : ℕ} (r : ℕ) (A : Matrix (Fin K) (Fin L) ℤ) (i : Fin K) (j : Fin L) :
    clip r A i j = A i j % (r:ℤ) := rfl

theorem clip_small {K L r : ℕ} (d : 0 < r) (A : Matrix (Fin K) (Fin L) ℤ) :
    Pivot.Small r.size (clip r A) := by
  intro i j
  rw [clip_apply]
  have p : 0 < (r:ℤ) := by omega
  have q := Int.emod_nonneg (A i j) p.ne'
  have e := Int.emod_lt_of_pos (A i j) p
  exact le_trans (show (A i j % (r:ℤ)).natAbs ≤ r by omega) (Nat.lt_size_self r).le

theorem clip_add {K : ℕ} (r : ℕ) (A B : Matrix (Fin K) (Fin K) ℤ) :
    clip r (clip r A + clip r B) = clip r (A+B) := by
  ext i j
  exact ((Int.mod_modEq _ _).add (Int.mod_modEq _ _) :
    A i j % r + B i j % r ≡ A i j+B i j [ZMOD r])

theorem clip_sub {K : ℕ} (r : ℕ) (A B : Matrix (Fin K) (Fin K) ℤ) :
    clip r (clip r A - clip r B) = clip r (A-B) := by
  ext i j
  exact ((Int.mod_modEq _ _).sub (Int.mod_modEq _ _) :
    A i j % r - B i j % r ≡ A i j-B i j [ZMOD r])

theorem clip_mul {K : ℕ} (r : ℕ) (A B : Matrix (Fin K) (Fin K) ℤ) :
    clip r (clip r A * clip r B) = clip r (A*B) := by
  ext i j
  rw [clip_apply,clip_apply,mul_apply,mul_apply,sum_int_mod,
    sum_int_mod _ _ (fun a => A i a*B a j)]
  congr 1
  apply sum_congr rfl
  intro a _
  exact (Int.mul_emod (A i a) (B a j) _).symm

theorem Brief.cap (p : Brief Γ n) : Can Γ (fun x => Fast.cap (n x)) :=
  p.factorial.mul p.factorial

theorem Entries.clip {A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
    (p : Entries Γ A) (z : Can Γ g) : Entries Γ fun x => Fast.clip (g x) (A x) := by
  intro Y Δ v i j r s
  exact (p v r s).mod (Signed.natural (z.pull v))

end WilliamsSSE.Paper.Fast
end
