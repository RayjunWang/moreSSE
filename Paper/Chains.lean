import Paper.Bounds
import Definitions.Def_WilliamsSSE_Matrices

/-!
# From integer walks to words over the nonnegative integers

The interface `Chain` is the predicate used by the decoding theorem.
The last result connects that predicate to the relation in Theorem 1.1.
-/
set_option autoImplicit false

namespace SSEID.Enrollment

open Matrix
variable {d b h : ℕ}

def natural (A : Square d) : NSquare d := A.map Int.toNat

theorem natural_spec {A : Square d} (hA : unsignedWidth b A) (i j : Fin d) :
    ((natural A i j : ℕ) : ℤ) = A i j ∧ natural A i j < 2^b := by
  have h := hA i j
  simp only [natural, Matrix.map_apply]
  constructor
  · exact Int.toNat_of_nonneg h.1
  · apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg h.1, Int.natCast_pow]
    exact h.2

theorem natural_mul {A B : Square d} (hA : unsignedWidth b A) (hB : unsignedWidth b B) :
    natural (A*B) = natural A * natural B := by
  ext i j
  have e : ((natural A * natural B) i j : ℤ) = (A * B) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k _ => by
      rw [Nat.cast_mul, (natural_spec hA i k).1, (natural_spec hB k j).1])
  simp only [natural, Matrix.map_apply] at e ⊢
  rw [← e, Int.toNat_natCast]

abbrev Pair (d : ℕ) := Bool → NSquare d

def exchange (f : Pair d) : Pair d := fun t => f (!t)

def boundedPair (b : ℕ) (f : Pair d) : Prop := ∀ t i j, f t i j < 2^b

def State.factors (s : State d) (e : Move d) (M : ℕ) : Pair d :=
  fun t => natural (if t then s.S e M else s.R e M)

inductive Path (b : ℕ) : NSquare d → NSquare d → List (Pair d) → Prop
  | nil (A) : Path b A A []
  | cons {A B C f xs} (hb : boundedPair b f) (hl : f false * f true = A)
      (hr : f true * f false = B) (tail : Path b B C xs) : Path b A C (f :: xs)

variable {A B C : NSquare d} {xs ys : List (Pair d)}

theorem State.factor_step (p : Params) (s : State d) {a : ℕ} (ha : a < p.lam)
    (bnd : Bounded p a s) (e : Move d) (he : s.eligible e) :
    Path p.b (natural (s.mat p.scale)) (natural ((s.update e).mat p.scale))
      [s.factors e p.scale] := by
  obtain ⟨hR,hS⟩ := bnd.factors he ha
  obtain ⟨hl,hr⟩ := s.swap e p.scale he
  refine .cons ?_ ?_ ?_ (.nil _)
  · intro t i j
    cases t
    · exact (natural_spec hR i j).2
    · exact (natural_spec hS i j).2
  · exact (natural_mul hR hS).symm.trans (congrArg natural hl)
  · exact (natural_mul hS hR).symm.trans (congrArg natural hr)

theorem Path.append (p : Path b A B xs) (q : Path b B C ys) : Path b A C (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons hb hl hr _ ih => exact .cons hb hl hr (ih q)

theorem Path.back (p : Path b A B xs) : Path b B A (xs.reverse.map exchange) := by
  induction p with
  | nil => exact .nil _
  | cons hb hl hr _ ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    exact ih.append (.cons (fun t => hb (!t)) hr hl (.nil _))

theorem Path.bound (p : Path b A B xs) (k : ℕ) (hk : k < xs.length) :
    boundedPair b xs[k] := by
  induction p generalizing k with
  | nil => simp at hk
  | cons hb hl hr t ih =>
    cases k with
    | zero => exact hb
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk)

theorem Path.first (p : Path b A B xs) (hn : 0 < xs.length) :
    xs[0] false * xs[0] true = A := by
  cases p with
  | nil => simp at hn
  | cons _ hl _ _ => exact hl

theorem Path.last (p : Path b A B xs) (k : ℕ) (hk : k + 1 = xs.length) :
    (xs[k]'(by omega)) true * (xs[k]'(by omega)) false = B := by
  induction p generalizing k with
  | nil => simp at hk
  | @cons A B C f xs hb hl hr t ih =>
    rw [List.length_cons] at hk
    cases k with
    | zero =>
      have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      cases t
      exact hr
    | succ k => exact ih k (by omega)

theorem Path.link (p : Path b A B xs) (k : ℕ) (hk : k+1 < xs.length) :
    (xs[k]'(by omega)) true * (xs[k]'(by omega)) false =
    xs[k+1] false * xs[k+1] true := by
  induction p generalizing k with
  | nil => simp at hk
  | @cons A B C f xs hb hl hr t ih =>
    rw [List.length_cons] at hk
    cases k with
    | zero => exact hr.trans (t.first (by omega)).symm
    | succ k => exact ih k (by omega)

def packFactors (xs : List (Pair d)) (hlen : xs.length = h+1) : Factors d h :=
  fun k t => (xs[k.val]'(by omega)) t

theorem Path.chain (p : Path b A B xs) (hlen : xs.length = h+1) :
    Chain b A B (packFactors xs hlen) := by
  refine ⟨fun m => p.bound m.val (by omega), ?_, ?_, ?_⟩
  · exact fun i j => congrArg (fun Q : NSquare d => Q i j) (p.first (by omega))
  · exact fun k i j => congrArg (fun Q : NSquare d => Q i j) (p.link k.val (by omega))
  · exact fun i j => congrArg (fun Q : NSquare d => Q i j) (p.last h hlen.symm)

end SSEID.Enrollment

namespace SSEID
open WilliamsSSE
variable {d b h : ℕ} {A B : Mat d} {z : Factors d h}

/-- Every accepted bounded word witnesses the precise relation of Theorem 1.1. -/
theorem Chain.sse (hz : Chain b A B z) :
    SSE ⟨d,Matrix.of A⟩ ⟨d,Matrix.of B⟩ := by
  let R (m : Fin (h+1)) := Matrix.of (z m false)
  let S (m : Fin (h+1)) := Matrix.of (z m true)
  have step (m : Fin (h+1)) : Elementary ⟨d,R m * S m⟩ ⟨d,S m * R m⟩ :=
    ⟨R m,S m,rfl,rfl⟩
  have mid (k : Fin h) : S k.castSucc * R k.castSucc = R k.succ * S k.succ :=
    Matrix.ext (hz.2.2.1 k)
  have run (m : Fin (h+1)) : SSE ⟨d,Matrix.of A⟩ ⟨d,S m * R m⟩ := by
    induction m using Fin.induction with
    | zero =>
      have hs : R 0 * S 0 = Matrix.of A := Matrix.ext hz.2.1
      rw [← hs]
      exact Relation.ReflTransGen.single (step 0)
    | succ k ih =>
      rw [mid k] at ih
      exact ih.tail (step k.succ)
  have hf : S (Fin.last h) * R (Fin.last h) = Matrix.of B := Matrix.ext hz.2.2.2
  rw [← hf]
  exact run (Fin.last h)

end SSEID
