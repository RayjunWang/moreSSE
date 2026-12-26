import Paper.TransportFactor

/-! # Reading the two orders of a product with one constant factor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]
variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}
variable {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
  {G : Matrix (Fin l) (Fin l) ℤ} {c₀ : Fin l → M} {z z' : SG.Vector N}

open Signed Williams.Components Williams.PositiveDelay Williams.Rounding Williams.Crossing
open Williams.Subdivision Williams.Action Williams.Rounding.Hub
open Filter WilliamsSSE.Delay
variable {E : Mat m m} {J : Mat d d}
variable {i j p q : Fin n} {L : Matrix (Fin n) (Fin n) Z} {x y : Z}
open Scan
variable {s t : List (Fin n)} {f : Vec (RingAt N)}
  {Y₁ Y₂ : Table (RingAt N)}
open TriangleSymbol
variable {l₁ l₂ r₁ r₂ : St (RingAt N)} {α β γ : ℕ}
variable {A₀ D₀ : Mat n n} {F₀ F₁ F₂ : ℕ → Mat n n}
  {B₀ B₁ B₂ : Matrix (Fin n) (Fin n) Z}

theorem code_int (v : Valid (castM P)) (l : ℕ) (i j : Fin n) :
    (code (castM P) l i j : ℤ) = ((1-P) i j).coeff (l+1) := by
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_natCast,code_cast v,← adjacency]
  exact series_coeff _ _

theorem Access.exchange (p : Access E a₀ P a) (q : Valid (castM Q)) (A : Mat n n)
    (edges : ∀ i j, Edge (L i j)) (f : 1-P=cm (ints A)*L) (g : 1-Q=L*cm (ints A)) :
    Access E a₀ Q (Marks.cols a (cm (ints A))) := by
  have v : Valid (castM (1-L)) := by rw [legal,sub_sub_cancel];exact edges
  apply p.factor q A (code_finite v)
  · intro l
    ext i j
    apply Nat.cast_injective (R:=ℤ)
    rw [code_int p.valid,f,Matrix.mul_apply,Polynomial.finsetSum_coeff,Matrix.mul_apply,
      Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    rw [Nat.cast_mul,code_int v,sub_sub_cancel]
    exact Polynomial.coeff_C_mul _
  intro l
  ext i j
  apply Nat.cast_injective (R:=ℤ)
  rw [code_int q,g,Matrix.mul_apply,Polynomial.finsetSum_coeff,Matrix.mul_apply,Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [Nat.cast_mul,code_int v,sub_sub_cancel]
  exact Polynomial.coeff_mul_C _ _ _

end WilliamsSSE.Paper.Transport
end
