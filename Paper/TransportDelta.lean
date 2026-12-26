import Paper.TransportRecorded

/-! # The unquotiented character and its change under a prescribed bijection -/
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

def variation (π π' : Plan.Match N J E) : Plan.Match N E E := fun i =>
  (π' i).symm.comp (π i)

theorem variation_value {G : Type} [AddCommGroup G] (F : Plan G)
    (u v : Plan.Match F.limit J E) : F.value (variation u v)=F.value u-F.value v := by
  unfold variation
  rw [F.value_comp (fun i => (v i).symm) u,F.value_inverse v,sub_eq_add_neg,add_comm]

/-- Transport from one common normalization to the requested identification.
Here the first matrix is the source of the requested periodic bijection. -/
def Delta (h : 0 < N) (J : Mat d d) (E : Mat m m) (b₀ : Fin d → M) (a₀ : Fin m → M)
    (π : Plan.Match N J E) (z : SG.Vector N) : Prop :=
  ∃ π' z', Recorded h E J a₀ b₀ π' z' ∧
    z=z' + (SG.plan N).value (variation π π')

theorem corrected (p : Path h M (ints E) (ints J) a₀ b₀ v w)
    (u : Recorded h E J a₀ b₀ π' z') :
    z' + (SG.plan N).value (variation π π') = (SG.plan N).value π + w := by
  have e := u.intrinsic
  rw [p.sg] at e
  erw [e,variation_value (SG.plan N) π π']
  abel

theorem delta_inverse (p : Path h M (ints E) (ints J) a₀ b₀ v w)
    (π : Plan.Match N J E) (z : SG.Vector N) :
    Delta h J E b₀ a₀ π z ↔ z = (SG.plan N).value π + w := by
  constructor
  · rintro ⟨π',z',u,rfl⟩
    exact corrected p u
  obtain ⟨π',u⟩ := recorded p
  rintro rfl
  exact ⟨π',_,u,(corrected p u).symm⟩

theorem sg_comparison (p : Path h M (ints E) (ints J) a₀ b₀ v w)
    (π : Plan.Match N E J) (z : SG.Vector N) :
    Delta h E J a₀ b₀ π z ↔ z = (SG.plan N).value π - w := by
  rw [sub_eq_add_neg]
  exact delta_inverse p.inv π z

theorem exact_pivot (p : Path h M (ints E) (ints J) a₀ b₀ v w) :
    ∃ π', Recorded h E J a₀ b₀ π' (endpoint h E - endpoint h J + v) ∧
      ∀ π, Delta h J E b₀ a₀ π (endpoint h E - endpoint h J + v +
        (SG.plan N).value (variation π π')) := by
  obtain ⟨π',u⟩ := recorded p
  exact ⟨π',u,fun _ => ⟨π',_,u,rfl⟩⟩

end WilliamsSSE.Paper.Transport
end
