import Paper.TransportPositive

/-! # The tracked correspondence, in the direction of the inverse column action -/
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
open Orbits Periods WilliamsSSE.Rotation WilliamsSSE.Detection
variable {π π' : Plan.Match N J E}

def combine (u : Moves E C₁) (v : Moves J C₂) (r : Plan.Match N C₁ C₂) :
    Plan.Match N J E := fun i =>
  ((Decoration.inspect N v i).comp (r i).symm).comp (Decoration.inspect N u i).symm

theorem combine_generic {G : Type} [AddCommGroup G] (F : Plan G)
    (u : Plan.Match F.limit E C₁) (v : Plan.Match F.limit J C₂)
    {r : Plan.Match F.limit C₁ C₂} (z : F.value r=0) :
    F.value (fun i => ((v i).comp (r i).symm).comp (u i).symm) =
      F.value v - F.value u := by
  rw [F.value_comp (fun i => (v i).comp (r i).symm) (fun i => (u i).symm),
    F.value_inverse u,F.value_comp v (fun i => (r i).symm),
    F.value_inverse r,z,neg_zero,add_zero,sub_eq_add_neg]

theorem combine_value (u : Moves E C₁) (v : Moves J C₂)
    {r : Plan.Match N C₁ C₂} (z : (SG.plan N).value r=0) :
    (SG.plan N).value (combine u v r)=
      (SG.plan N).value (Decoration.inspect N v) - (SG.plan N).value (Decoration.inspect N u) := by
  exact combine_generic (SG.plan N) (Decoration.inspect N u) (Decoration.inspect N v) z

theorem finite_iso (E : Mat m m) (J : Mat d d) (j : ℕ) [NeZero j] :
    Finite (Iso (wheel j E) (wheel j J)) := by
  apply Finite.of_injective (fun f : Iso (wheel j E) (wheel j J) => (f.e : Exact j E → Exact j J))
  rintro ⟨x,h⟩ ⟨y,g⟩ t
  have u : x=y := Equiv.ext (congrFun t)
  subst y
  rfl

theorem finite_match (E : Mat m m) (J : Mat d d) (N : ℕ) : Finite (Plan.Match N E J) := by
  let _ : ∀ i : Fin N, Finite (Iso (wheel (i.val+1) E) (wheel (i.val+1) J)) :=
    fun _ => finite_iso _ _ _
  unfold Plan.Match
  infer_instance

end WilliamsSSE.Paper.Transport
end
