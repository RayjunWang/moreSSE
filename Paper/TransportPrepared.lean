import Paper.TransportCorrection

/-! # Completion of a single endpoint at both precisions -/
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

theorem Allocated.finish {a : 0 < K} (d : Model (Bridge.turn (ints E)) a₀)
    (b : Blueprint a E recipe) (y : Allocated e (shapes recipe) rs)
    (o : Origin X recipe rs) (w : spare k e) (h : 0 < N) (t : N ≤ K)
    (r : (ordered (shapes recipe)).length ≤ n) :
    ∃ Q c, Output a Q (target n (ordered (shapes recipe))) ∧ Access E a₀ Q c ∧
      Nonempty (Arrow h e (present X (ints E)) Q (names X a₀) c
        (norm N k e X (ints E)) (chart N k e Q) (correction h (shapes recipe))) := by
  obtain ⟨Q,g,f⟩ := b.normalize o y.nd d w
  have z := g.arranged y
  have j : push (downgrade t) (norm K k e X (ints E))=norm N k e X (ints E) :=
    chart_drop t h (augmentation (legal_linear _))
  have p : push (downgrade t) (terms a e k (assigned rs))=
      (encode h (correction h (shapes recipe))).val * chart N k e Q := by
    have u : Elementary.layer Q 0=1 := augmentation z.valid
    rw [terms_drop h a t,sorted_cost y w h,← chart_drop t h u,z.chart r w,terms_drop h a t]
  obtain ⟨c,i,l⟩ := f.result h t j p (pad X d)
  exact ⟨Q,c,z,i,l⟩

end WilliamsSSE.Paper.Transport
end
