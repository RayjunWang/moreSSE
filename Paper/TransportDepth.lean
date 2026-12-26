import Paper.TransportEvaluation

/-! # A short periodic word never reaches a delay as large as its period -/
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
variable {a' b' : (RingAt N)ˣ} {u v' : RingAt N}
open Sorting
variable {d₀ b₁ : ℕ} {g g' : List ℕ}
variable {xs ys : List (Fin n × ℕ)} {b₀' : Fin n}
variable {r : Lane n} {rs rt : List (Lane n)}
variable {r₀ : List ℕ} {G₀ : List (List ℕ)}
variable {recipe : Fin m → List ℕ}
variable {other : Fin d → List ℕ} {uK : 0 < K}
open scoped Fin.CommRing Fin.NatCast
variable {H : ℕ} {C₁ C₂ : Mat l l} {o : Fin l ≃ Site H (Fin n)}
  {g₁ g₂ : Fin l → M} {j₀ : ℕ} [NeZero j₀]

theorem periodic_height (f : Fin j₀ → ℤ)
    (p : ∀ i, f (i+1) < 0 → f i=f (i+1)+1) (i : Fin j₀) :
    -(j₀ : ℤ) < f i := by
  by_contra! b
  have inc (t : ℕ) (w : t ≤ j₀) : f (i-(t:Fin j₀))=f i+t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := ih (by omega)
      rw [Nat.cast_succ,← sub_sub]
      have d := p (i-(t:Fin j₀)-1)
      rw [sub_add_cancel,h] at d
      rw [d (by omega)]
      omega
  have e := inc j₀ le_rfl
  have y := NeZero.pos j₀
  simp only [Fin.natCast_self,sub_zero] at e
  omega

theorem companion_entry (H : ℕ) (P : Matrix (Fin n) (Fin n) Z)
    (i j : Site H (Fin n)) :
    Delay.companion H P i j =
      (if height i=height j+1 then (1 : Delay.Block (Fin n)) else 0) i.2 j.2 +
      (if height j=0 then Delay.lane P (height i) else 0) i.2 j.2 := by
  rfl

theorem height_next (f : ints C₁ = (Delay.companion H P).submatrix o o)
    (x : Periods.Point j₀ C₁) (i : Fin j₀)
    (v : height (o (x.val (i+1)).1)<0) :
    height (o (x.val i).1)=height (o (x.val (i+1)).1)+1 := by
  by_contra e
  have t : (C₁ (x.val i).1 (x.val (i+1)).1:ℤ)=0 := by
    change ints C₁ (x.val i).1 (x.val (i+1)).1=0
    rw [f,submatrix_apply,companion_entry,if_neg e,if_neg v.ne,Matrix.zero_apply,add_zero]
  have b := x.property i
  omega

end WilliamsSSE.Paper.Transport
end
