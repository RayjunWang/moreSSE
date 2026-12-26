import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin

/-!
# SSE identification — algebra used by the proof

The primitives below concern arithmetic and consistency. No probabilistic
security assumption or computational indistinguishability is encoded as an axiom.
-/

namespace SSEID

section Digits

private theorem odd_cancel {w : ℕ} (x y : ZMod (2 ^ w))
    (ho : ¬2 ∣ x.val) (h : x * y = 0) : y = 0 := by
  have hco : x.val.Coprime (2 ^ w) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right _
  have hu := ZMod.coe_mul_inv_eq_one _ hco
  rw [ZMod.natCast_zmod_val] at hu
  calc
    y = x⁻¹ * x * y := by rw [mul_comm x⁻¹, hu, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

/-- An idempotent modulo 2^w with positive w is a bit, even with zero divisors. -/
theorem is_bit {w : ℕ} (hw : 0 < w) (x : ZMod (2 ^ w)) :
    x * x - x = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro he
    have hz : x * (1 - x) = 0 := by rw [mul_sub, mul_one, sub_eq_zero.mp he, sub_self]
    by_cases hx : 2 ∣ x.val
    · left
      have hn : ¬2 ∣ (1 - x).val := by
        intro hy
        let f := ZMod.castHom (dvd_pow_self (2 : ℕ) hw.ne') (ZMod 2)
        have reduce (z : ZMod (2 ^ w)) (h : 2 ∣ z.val) : f z = 0 := by
          have ha : f (z.val : ZMod (2^w)) = 0 := by
            rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact h
          rwa [ZMod.natCast_zmod_val] at ha
        have hzero := reduce (1 - x) hy
        rw [map_sub, map_one, reduce x hx, sub_zero] at hzero
        exact one_ne_zero hzero
      exact odd_cancel _ _ hn (by rw [mul_comm, hz])
    · right
      exact (sub_eq_zero.mp (odd_cancel _ _ hx hz)).symm
  · rintro (rfl | rfl) <;> simp

/-- A length-b word, least significant digit first. -/
def decode {R : Type} [CommSemiring R] {b : ℕ} (x : Fin b → R) : R :=
  ∑ j : Fin b, (2 : R) ^ j.val * x j

theorem decode_bound {b : ℕ} (x : Fin b → ℕ) (h : ∀ j, x j ≤ 1) :
    decode x < 2 ^ b := by
  induction b with
  | zero => simp [decode]
  | succ b ih =>
    have hb := ih (fun j => x j.succ) (fun j => h j.succ)
    have eq : decode x = x 0 + 2 * decode (fun j : Fin b => x j.succ) := by
      unfold decode
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [eq, pow_succ]
    have := h 0
    omega

theorem cast_decode {b w : ℕ} (x : Fin b → ZMod (2 ^ w)) :
    ((decode (fun j => (x j).val) : ℕ) : ZMod (2 ^ w)) = decode x := by
  simp [decode, Nat.cast_sum]

theorem decode_small {b w : ℕ} (hw : 0 < w) (x : Fin b → ZMod (2 ^ w))
    (hx : ∀ j, x j * x j - x j = 0) :
    decode (fun j => (x j).val) < 2 ^ b := by
  refine decode_bound _ fun j => ?_
  rcases (is_bit hw _).mp (hx j) with h | h
  · simp [h]
  · rw [h, ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _

end Digits

/-- A single entry of a product of two bounded natural matrices cannot wrap. -/
theorem dot_bound {d b w : ℕ} (hd : 0 < d) (hw : d * 2 ^ (2 * b) ≤ 2 ^ w)
    (a c : Fin d → ℕ) (ha : ∀ j, a j < 2 ^ b) (hc : ∀ j, c j < 2 ^ b) :
    (∑ j, a j * c j) < 2 ^ w := by
  let _ : NeZero d := ⟨hd.ne'⟩
  calc
    (∑ j, a j * c j) < ∑ _j : Fin d, (2 : ℕ) ^ b * 2 ^ b := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro j _
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (c j) (ha j).le)
        (Nat.mul_lt_mul_of_pos_left (hc j) (by positivity))
    _ = d * 2 ^ (2 * b) := by rw [two_mul, pow_add]; simp
    _ ≤ 2 ^ w := hw

theorem exact_eq {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (a : ZMod (2 ^ w)) = b ↔ a = b := by
  constructor
  · intro h
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using
      congrArg ZMod.val h
  · intro h; rw [h]

end SSEID

namespace SSEID

section Cyclic

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- The degree-two identity in inclusion-exclusion form. -/
def Quad (f : X → Y) : Prop :=
  ∀ x y z, f (x + y + z) =
    f (x + y) + f (y + z) + f (z + x) - f x - f y - f z + f 0

theorem Quad.const (c : Y) : Quad (fun _ : X => c) := by
  intro x y z
  abel

theorem Quad.of_add {f : X → Y} (hf : ∀ a b, f (a + b) = f a + f b) : Quad f := by
  have h : f 0 = 0 := by simpa using (hf 0 0).symm
  intro x y z
  simp only [hf, h]
  abel

theorem Quad.sub {f g : X → Y} (hf : Quad f) (hg : Quad g) :
    Quad (fun x => f x - g x) := by
  intro x y z
  simp only [hf x y z, hg x y z]
  abel

theorem Quad.sum {ι : Type} [Fintype ι] {f : ι → X → Y} (h : ∀ i, Quad (f i)) :
    Quad (fun x => ∑ i, f i x) := by
  intro x y z
  simp only [fun i => h i x y z, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem Quad.product {R : Type} [CommRing R] {f g : X → R}
    (hf : ∀ a b, f (a + b) = f a + f b)
    (hg : ∀ a b, g (a + b) = g a + g b) : Quad (fun x => f x * g x) := by
  have h : f 0 = 0 := by simpa using (hf 0 0).symm
  intro x y z
  simp only [hf, hg, h]
  ring

/-- The three public responses for a fixed residual. -/
def ans (f : X → Y) (c : Y) (x y : X) (r s : Y) : Y :=
  f (x + y) - f y + c + r - s

theorem three_add {f : X → Y} (hf : Quad f) (x y z : X) (r s t : Y) :
    ans f (f 0) x y r s + ans f 0 y z s t + ans f 0 z x t r = f (x+y+z) := by
  rw [hf]
  unfold ans
  abel

/-- Given two adjacent views, each possible next public value has
exactly one preimage in the hidden mask. -/
theorem mask_unique (f : X → Y) (c : Y) (x y : X) (r target : Y) :
    ∃! s, ans f c x y r s = target := by
  unfold ans
  refine ⟨f (x+y) - f y + c + r - target, ?_, ?_⟩
  · abel
  · intro s hs
    rw [← hs]
    abel

theorem missing_share_unique (secret x y : X) : ∃! z, x + y + z = secret := by
  exact ⟨secret - (x+y), by abel, fun z h => by rw [← h]; abel⟩

end Cyclic

section Word
variable {d b h w : ℕ}

/-- Factor number in a word of length h+1, side (false for R), row, column, bit. -/
abbrev Idx (d b h : ℕ) := Fin (h+1) × Bool × Fin d × Fin d × Fin b
abbrev Data (d b h w : ℕ) := Idx d b h → ZMod (2 ^ w)
abbrev Mat (d : ℕ) := Fin d → Fin d → ℕ
abbrev Factors (d h : ℕ) := Fin (h+1) → Bool → Mat d

inductive Gate (d b h : ℕ)
  | bit (p : Idx d b h)
  | start (i j : Fin d)
  | mid (m : Fin h) (i j : Fin d)
  | stop (i j : Fin d)

def cell {R : Type} [CommSemiring R] (x : Idx d b h → R)
    (m : Fin (h+1)) (s : Bool) (i j : Fin d) : R :=
  decode fun k => x (m,s,i,j,k)

def entry {R : Type} [CommSemiring R] (x : Idx d b h → R)
    (m : Fin (h+1)) (s : Bool) (i j : Fin d) : R :=
  ∑ a, cell x m s i a * cell x m (!s) a j

def residual (A B : Mat d) (g : Gate d b h) (x : Data d b h w) : ZMod (2 ^ w) :=
  match g with
  | .bit p => x p * x p - x p
  | .start i j => entry x 0 false i j - A i j
  | .mid m i j => entry x m.castSucc true i j - entry x m.succ false i j
  | .stop i j => entry x (Fin.last h) true i j - B i j

theorem cell_add (x y : Data d b h w) (m : Fin (h+1)) (s : Bool) (i j : Fin d) :
    cell (x+y) m s i j = cell x m s i j + cell y m s i j := by
  simp only [cell, decode, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem entry_quad (m : Fin (h+1)) (s : Bool) (i j : Fin d) :
    Quad (fun x : Data d b h w => entry x m s i j) := by
  unfold entry
  exact Quad.sum (f := fun a x => cell x m s i a * cell x m (!s) a j)
    (fun a => Quad.product (fun x y => cell_add x y m s i a)
      (fun x y => cell_add x y m (!s) a j))

theorem residual_quad (A B : Mat d) (g : Gate d b h) :
    Quad (fun x : Data d b h w => residual A B g x) := by
  cases g with
  | bit p =>
    have hp : ∀ x y : Data d b h w, (x+y) p = x p + y p := fun _ _ => rfl
    exact (Quad.product (f := fun x : Data d b h w => x p) (g := fun x : Data d b h w => x p) hp hp).sub
      (Quad.of_add (f := fun x : Data d b h w => x p) hp)
  | start i j =>
    exact (entry_quad (b:=b) (w:=w) (h:=h) 0 false i j).sub (Quad.const _)
  | mid m i j =>
    exact (entry_quad (b:=b) (w:=w) m.castSucc true i j).sub
      (entry_quad m.succ false i j)
  | stop i j =>
    exact (entry_quad (b:=b) (w:=w) (Fin.last h) true i j).sub (Quad.const _)

end Word
end SSEID

namespace SSEID
section Exact

variable {d b h w : ℕ}

def readFactors (x : Data d b h w) : Factors d h :=
  fun m s i j => decode fun k => (x (m,s,i,j,k)).val

def prodEntry (z : Factors d h) (m : Fin (h+1)) (s : Bool) (i j : Fin d) : ℕ :=
  ∑ a, z m s i a * z m (!s) a j

/-- Exactly the bounded natural chain equations. The Boolean records which of
the two factors is multiplied first. -/
def Chain (b : ℕ) (A B : Mat d) (z : Factors d h) : Prop :=
  (∀ m s i j, z m s i j < 2 ^ b) ∧
  (∀ i j, prodEntry z 0 false i j = A i j) ∧
  (∀ (m : Fin h) i j, prodEntry z m.castSucc true i j = prodEntry z m.succ false i j) ∧
  (∀ i j, prodEntry z (Fin.last h) true i j = B i j)

theorem prod_cast (x : Data d b h w) (m : Fin (h+1)) (s : Bool) (i j : Fin d) :
    (prodEntry (readFactors x) m s i j : ZMod (2 ^ w)) = entry x m s i j := by
  simp [prodEntry, readFactors, entry, cell, decode]

theorem residual_iff (hd : 0 < d) (hw : 0 < w)
    (size : d * 2 ^ (2 * b) ≤ 2 ^ w) (A B : Mat d)
    (hA : ∀ i j, A i j < 2 ^ w) (hB : ∀ i j, B i j < 2 ^ w)
    (x : Data d b h w) :
    (∀ g, residual A B g x = 0) ↔
      (∀ p, x p = 0 ∨ x p = 1) ∧ Chain b A B (readFactors x) := by
  constructor
  · intro hz
    have hb : ∀ m s i j, readFactors x m s i j < 2 ^ b := by
      intro m s i j
      exact decode_small hw (fun k => x (m,s,i,j,k)) (fun k => hz (.bit (m,s,i,j,k)))
    have hp : ∀ m s i j, prodEntry (readFactors x) m s i j < 2 ^ w := by
      intro m s i j
      exact dot_bound hd size (fun a => readFactors x m s i a)
        (fun a => readFactors x m (!s) a j) (hb m s i) (fun a => hb m (!s) a j)
    refine ⟨fun p => (is_bit hw _).mp (hz (.bit p)), hb, ?_, ?_, ?_⟩
    · intro i j
      apply (exact_eq (hp _ _ _ _) (hA i j)).mp
      rw [prod_cast]
      exact sub_eq_zero.mp (hz (.start i j))
    · intro m i j
      apply (exact_eq (hp _ _ _ _) (hp _ _ _ _)).mp
      rw [prod_cast, prod_cast]
      exact sub_eq_zero.mp (hz (.mid m i j))
    · intro i j
      apply (exact_eq (hp _ _ _ _) (hB i j)).mp
      rw [prod_cast]
      exact sub_eq_zero.mp (hz (.stop i j))
  · rintro ⟨hbits, _, hi, hm, hf⟩ g
    cases g with
    | bit p => exact (is_bit hw _).mpr (hbits p)
    | start i j => simp only [residual, ← prod_cast, hi, sub_self]
    | mid m i j => simp only [residual, ← prod_cast, hm, sub_self]
    | stop i j => simp only [residual, ← prod_cast, hf, sub_self]

/-- A consistency theorem. Its hypotheses are the three verified equations
for a *common* triple of views and the zero-sum check. -/
theorem consistent_openings (hd : 0 < d) (hw : 0 < w)
    (size : d * 2 ^ (2 * b) ≤ 2 ^ w) (A B : Mat d)
    (hA : ∀ i j, A i j < 2 ^ w) (hB : ∀ i j, B i j < 2 ^ w)
    (x y z : Data d b h w)
    (r s t a c e : Gate d b h → ZMod (2 ^ w))
    (hzero : ∀ g, a g + c g + e g = 0)
    (h0 : ∀ g, a g = ans (residual A B g) (residual A B g 0) x y (r g) (s g))
    (h1 : ∀ g, c g = ans (residual A B g) 0 y z (s g) (t g))
    (h2 : ∀ g, e g = ans (residual A B g) 0 z x (t g) (r g)) :
    Chain b A B (readFactors (x+y+z)) := by
  have hz : ∀ g, residual A B g (x+y+z) = 0 := by
    intro g
    have hv := hzero g
    rw [h0, h1, h2, three_add (residual_quad A B g)] at hv
    exact hv
  exact ((residual_iff hd hw size A B hA hB _).mp hz).2

end Exact

theorem repetition (t : ℕ) : ((3 : ℚ) / 4) ^ (3 * t) ≤ ((1 : ℚ) / 2) ^ t := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end SSEID

namespace SSEID
section PairCoins
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- One cyclic rotation is a permutation of the two independent share coins.
The other adjacent pair follows by a second application. -/
def rotatePair (secret : X) : (X × X) ≃ (X × X) where
  toFun p := (p.2, secret - p.1 - p.2)
  invFun p := (secret - p.1 - p.2, p.1)
  left_inv p := by ext <;> dsimp; abel
  right_inv p := by ext <;> dsimp; abel

/-- Conditional on the first two shares (now in the selected cyclic order),
replacing the hidden mask with the next public output is an involution.
This also preserves the full uniform coin space when the first two shares
and their masks are included as coordinates. -/
def maskCoins (f : X → Y) (secret : X) (c : Y) :
    ((X × X) × (Y × Y × Y)) ≃ ((X × X) × (Y × Y × Y)) where
  toFun p := (p.1, p.2.1, p.2.2.1,
    ans f c p.1.2 (secret - p.1.1 - p.1.2) p.2.2.1 p.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.1,
    ans f c p.1.2 (secret - p.1.1 - p.1.2) p.2.2.1 p.2.2.2)
  left_inv p := by ext <;> dsimp [ans]; abel
  right_inv p := by ext <;> dsimp [ans]; abel

theorem third_forced {f : X → Y} (hf : Quad f) (secret x y : X)
    (a b c r s t : Y) (h : f secret = 0) (hconst : a + b + c = f 0) :
    ans f c (secret - x - y) x t r =
    -ans f a x y r s - ans f b y (secret - x - y) s t := by
  have hz := hf x y (secret - x - y)
  rw [show x + y + (secret - x - y) = secret by abel, h, ← hconst] at hz
  unfold ans
  apply sub_eq_zero.mp
  calc
    _ = f (x+y) + f (y + (secret-x-y)) + f ((secret-x-y)+x)
        - f x - f y - f (secret-x-y) + (a+b+c) := by abel
    _ = 0 := hz.symm

end PairCoins

/-- For a fixed string and fixed prover tape, a strategy may choose a
different acceptance mask and subtree at every main-path prefix. -/
inductive Tree : ℕ → Type where
  | done : Tree 0
  | next {n : ℕ} (pass : Fin 4 → Bool) (branch : Fin 4 → Tree n) : Tree (n+1)

def covers (p : Fin 4 → Bool) : Prop :=
  (p 0 = true ∨ p 3 = true) ∧ p 1 = true ∧ p 2 = true

open scoped Classical in
noncomputable def survivors : {r : ℕ} → Tree r → ℕ
  | _, .done => 1
  | _, .next p b =>
    if covers p then 0 else ∑ e : Fin 4, if p e then survivors (b e) else 0

/-- Uncovered nodes pass at most three raw challenges. -/
theorem pass_bound (p : Fin 4 → Bool) (h : ¬covers p) :
    (∑ e : Fin 4, if p e then 1 else (0 : ℕ)) ≤ 3 := by
  have aux : ∀ a b c d : Bool, ¬((a = true ∨ d = true) ∧ b = true ∧ c = true) →
      (if a then 1 else (0 : ℕ)) + ((if b then 1 else 0) +
        ((if c then 1 else 0) + (if d then 1 else 0))) ≤ 3 := by decide
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact aux _ _ _ _ h

/-- Of 4^r sequences of verifier challenges, at most 3^r yield all accepts
without a single full-coverage prefix. This allows adaptive continuations. -/
theorem survivor_bound {r : ℕ} (tree : Tree r) : survivors tree ≤ 3 ^ r := by
  classical
  induction tree with
  | done => simp [survivors]
  | @next n p b ih =>
    rw [survivors]
    split
    · exact Nat.zero_le _
    · rename_i hp
      calc
        _ ≤ ∑ e : Fin 4, (if p e then 1 else (0 : ℕ)) * 3^n := by
          apply Finset.sum_le_sum
          intro e _
          by_cases h : p e = true
          · simpa only [h, ↓reduceIte, one_mul] using ih e
          · simp [h]
        _ ≤ 3 * 3^n := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (pass_bound p hp)
        _ = 3 ^ (n+1) := by ring

end SSEID
