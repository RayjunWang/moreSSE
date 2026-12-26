import Paper.SmallFront

/-! # The constant columns and the quotient on row differences -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}

def lastArm (V : M2) : Matrix (Fin 2) Unit Z :=
  Matrix.of fun i _ => 1-(V i 0+V i 1)

def whole (V : M2) := left V (lastArm V)

def identical (s : Slot → Z) : M3 := Matrix.of fun _ j => s j

def presentation (V : M2) (s : Slot → Z) := whole V - identical s

theorem fixes (V : M2) (i : Slot) : ∑ j, whole V i j = 1 := by
  cases i with
  | inl i => simp [Fintype.sum_sum_type,Fin.sum_univ_two,whole,left,lastArm]
  | inr j => simp [Fintype.sum_sum_type,whole,left]

theorem drops (r : Phase.Rail.Reads S (presentation V s)) (n : ℕ) :
    drop * ints (S n) = (-Elementary.layer V (n+1)) * drop := by
  rw [r]
  ext i j
  rw [dropped]
  cases j with
  | inl j =>
    simp [presentation,identical,whole,left,coeff_sub,Matrix.mul_apply,drop,Elementary.layer]
  | inr j =>
    simp [presentation,identical,whole,left,lastArm,coeff_sub,coeff_one,coeff_add,
      Matrix.mul_apply,drop,Elementary.layer,Fin.sum_univ_two]

theorem erase (r : Phase.Rail.Reads S (presentation V s)) (b : Delay.Fits (m+1) V)
    (u : V.det=1) : repeatBlock m drop * ints (front m S ^ (2*(m+1))) = 0 := by
  have h := intertwine m (drops r)
  rw [ints_pow,integral,← pass h.symm,vanishes b u,Matrix.zero_mul]

def incidence (m : ℕ) : Matrix (Deck m Slot) (Fin (m+1)) ℕ :=
  Matrix.of fun i j => if i.1 = j then 1 else 0

theorem duplicate {I : Type} (U : Matrix (Fin (m+1)) I ℕ) (i : Deck m Slot) (j : I) :
    (incidence m * U) i j = U i.1 j := by simp [incidence,Matrix.mul_apply]

theorem cancellation {I : Type} {A B : Matrix (Fin (m+1)) I ℕ}
    (h : incidence m * A = incidence m * B) : A = B := by
  ext i j
  have e := congrFun (congrFun h (i,.inl 0)) j
  simpa only [duplicate] using e

def scalar (m : ℕ) (p : ℕ → ℕ) := (Renewal.graph m p)ᵀ

theorem square (l : ∀ n : Fin (m+1), ∀ r, ∑ b, S n.val r b = p (n.val+1)) :
    front m S * incidence m = incidence m * scalar m p := by
  ext ⟨i,r⟩ j
  rw [duplicate,Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ t, ∑ b, front m S (i,r) (t,b)*incidence m (t,b) j) =
    Renewal.graph m p j i
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [incidence,Matrix.of_apply,if_true,mul_one]
    cases i using Fin.cases with
    | zero => simp only [home,l,Renewal.back]
    | succ t =>
      have h : t.val = j.val ↔ j=t.castSucc := ⟨fun e => Fin.ext e.symm,fun e => e ▸ rfl⟩
      by_cases e : j=t.castSucc <;> simp [Renewal.graph,h,e,next_level]
  intro t _ ne
  simp [incidence,ne]

end WilliamsSSE.Paper.SmallGraphs
end

