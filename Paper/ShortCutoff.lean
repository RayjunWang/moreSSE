import Paper.ShortEntry

/-!
# Low-coefficient equality is precisely equality of edge multiplicities
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Rounding.Hub Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

namespace PrivateGraph

variable {m' : ℕ} {Q : Matrix (Fin n) (Fin n) Z}
  {e : Fin m ≃ Vertex H P} {f : Fin m' ≃ Vertex H Q}

open Williams.Restriction.Truncation Williams.StationaryTriangles
variable {K N : ℕ} {F : Mat l l} {v : Fin n → M} {s : Fin n ↪ ℕ}

def Agree (P Q : Matrix (Fin n) (Fin n) Z) (K : ℕ) : Prop :=
  ∀ p, p+1 < K → ∀ i j, count P p i j = count Q p i j

theorem cast_count (x : Valid (castM P)) (p : ℕ) (i j : Fin n) :
    (count P p i j : ℤ) = - (P i j).coeff (p+1) := by
  have a : Phase.Rail.Reads (code (castM P)) P := Phase.Rail.reads P (Equiv.refl _) x
  have r : (code (castM P) p i j : ℤ) = -(P i j).coeff (p+1) :=
    congrFun (congrFun (a p) i) j
  change (((-(P i j).coeff (p+1)).toNat : ℕ) : ℤ) = _
  rw [← r,Int.toNat_natCast]

theorem agrees (x : Valid (castM P)) (y : Valid (castM Q)) :
    Agree P Q K ↔ (reduce K).mapMatrix P = (reduce K).mapMatrix Q := by
  constructor
  · intro w
    apply Matrix.ext
    intro i j
    change reduce K (P i j) = reduce K (Q i j)
    rw [← sub_eq_zero,← map_sub,Euler.zero_mod,Polynomial.X_pow_dvd_iff]
    intro d k
    rw [Polynomial.coeff_sub,sub_eq_zero]
    cases d with
    | zero =>
      have e : Elementary.layer P 0 = Elementary.layer Q 0 :=
        (show Elementary.layer P 0 = 1 from augmentation x).trans
          (show Elementary.layer Q 0 = 1 from augmentation y).symm
      exact congrFun (congrFun e i) j
    | succ p =>
      have a := congrArg (Nat.cast : ℕ → ℤ) (w p k i j)
      rw [cast_count x,cast_count y] at a
      exact neg_injective a
  intro w p k i j
  have q := Transport.reduce_coeff (x := P i j) (y := Q i j)
    (congrFun (congrFun w i) j) k
  apply Nat.cast_injective (R := ℤ)
  rw [cast_count x,cast_count y,q]

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
