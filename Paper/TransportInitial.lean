import Paper.TransportEdges

/-! # A graph already in unit time -/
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

theorem linear_coeff (E : Mat m m) (i j : Fin m) (l : ℕ) :
    ((1-Bridge.turn (ints E)) i j).coeff l=if l=1 then (E i j:ℤ) else 0 := by
  simp [Bridge.turn,cm,ints,Polynomial.coeff_X,eq_comm]

theorem legal_linear (E : Mat m m) : Valid (castM (Bridge.turn (ints E))) := by
  rw [legal]
  intro i j
  simp only [Edge,linear_coeff]
  refine ⟨by simp,fun l => ?_⟩
  split <;> simp

theorem linear_series (E : Mat m m) (l : ℕ) :
    code (castM (Bridge.turn (ints E))) l=if l=0 then E else 0 := by
  ext i j
  apply Nat.cast_injective (R:=ℝ)
  rw [code_cast (legal_linear E),← adjacency]
  change PowerSeries.coeff _ (series _) = _
  rw [series_coeff,linear_coeff]
  split <;> simp_all

abbrev stage (E : Mat m m) : Expansion (code (castM (Bridge.turn (ints E)))) where
  R := Fin m
  C := 0
  B := 0
  N := 0
  nil := ⟨1,pow_one _⟩
  coeff := by intro j;simp [linear_series]

theorem Access.starting (x : Model (Bridge.turn (ints E)) a₀) (p : Route E J a₀ b₀) :
    Access E a₀ (Bridge.turn (ints J)) b₀ := by
  let U := hcat (1:Mat d d) (0:Mat d d)
  let V := vcat J (0:Mat d d)
  have z : U*V=J := by simp [U,V,hv]
  have g : V*U=(stage J).graph := by simp [U,V,Expansion.graph,stage,vh,linear_series]
  have q : Route J (stage J).graph b₀ (Marks.cols b₀ (cm (ints U))) :=
    Route.forward b₀ (Action.Word.step U V z g)
  refine ⟨x,legal_linear J,_,_,p.join q,?_⟩
  have e : U*Action.first (Fin d) (Fin d)=1 := by simp [U,Action.first,hv]
  have y : ints (1:Mat d d)=1 := Matrix.map_one _ (map_zero _) (map_one _)
  rw [seeds,← cols_mul,← cm_mul,← ints_mul,e,y,Delay.cols_one]

end WilliamsSSE.Paper.Transport
end
