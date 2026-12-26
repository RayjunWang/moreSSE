import Paper.SmallSeparation

/-! # Literal integer coefficient lists for the two examples -/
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
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}

abbrev PairTable := Matrix (Fin 2) (Fin 2) (List ℤ)

def sequence : List ℤ → Z
  | [] => 0
  | r::u => C r+sequence u*X

def poly (u : List ℤ) := sequence u*X

theorem sequence_coeff (u : List ℤ) (n : ℕ) : (sequence u).coeff n = u.getD n 0 := by
  induction u generalizing n with
  | nil => simp [sequence,List.getD]
  | cons r u ih =>
    cases n <;> rw [sequence,coeff_add,coeff_C] <;> simp [coeff_mul_X,ih,List.getD]

theorem poly_zero (u : List ℤ) : (poly u).coeff 0 = 0 := by simp [poly]

theorem poly_coeff (u : List ℤ) (n : ℕ) : (poly u).coeff (n+1) = u.getD n 0 := by
  rw [poly,coeff_mul_X,sequence_coeff]

theorem beyond {α : Type} {u : List α} (r : α) (h : u.length ≤ n) :
    u.getD n r = r := by simp [List.getD,List.getElem?_eq_none h]

def weight (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => l.getD r 0

def share (i : Slot) (r : ℕ) : ℤ :=
  Sum.elim (fun _ => ((r/3 : ℕ):ℤ)) (fun _ => (r:ℤ)-2*((r/3 : ℕ):ℤ)) i

def part (l : List ℕ) (i : Slot) := poly (l.map (share i))
def denominator (l : List ℕ) : Z := 1-poly (l.map Nat.cast)
def twoRows (c : PairTable) : M2 := 1+Matrix.of fun i j => poly (c i j)

theorem denominator_zero (l : List ℕ) : (denominator l).coeff 0 = 1 := by
  rw [denominator,coeff_sub,poly_zero,sub_zero,coeff_one_zero]

theorem denominator_eq (l : List ℕ) : denominator l = 1-∑ i, part l i := by
  unfold denominator
  congr 1
  induction l with
  | nil => simp [part,poly,sequence]
  | cons b l ih =>
    have t : ∑ i, share i b = (b:ℤ) := by
      simp [share,Fintype.sum_sum_type]
    simp only [part,poly,List.map_cons,sequence,add_mul,Finset.sum_add_distrib,
      ← Finset.sum_mul,← map_sum,t,map_natCast]
    simp only [part,poly,← Finset.sum_mul] at ih
    rw [ih]

theorem source_start (l : List ℕ) : Elementary.layer (source (part l)) 0 = 1 := by
  ext i j
  by_cases h : i=j <;> simp [Elementary.layer,source,identical,part,coeff_sub,poly_zero,one_apply,h]

theorem twoRows_start (c : PairTable) : Elementary.layer (twoRows c) 0 = 1 := by
  ext i j
  by_cases h : i=j <;> simp [Elementary.layer,twoRows,coeff_add,poly_zero,one_apply,h]

theorem twoRows_next (c : PairTable) (i j : Fin 2) (n : ℕ) :
    (twoRows c i j).coeff (n+1) = (c i j).getD n 0 := by
  by_cases h : i=j <;> simp [twoRows,coeff_add,poly_coeff,one_apply,h,coeff_one]

theorem table_degree {c : PairTable} (t : ∀ i j, (c i j).length ≤ m+1) :
    Fits (m+1) (twoRows c) := by
  refine ⟨twoRows_start _,?_⟩
  rintro (_|n) q
  · omega
  ext i j
  exact (twoRows_next c i j n).trans (beyond _ ((t i j).trans (by omega)))

end WilliamsSSE.Paper.SmallGraphs
end

