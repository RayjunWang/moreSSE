import Paper.TransportPrepared

/-! # Moving from the standard positions to the assigned positions at zero charge -/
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

theorem spare.extra (w : spare k e) : k ∉ List.ofFn e := by
  rw [List.ofFn_eq_map];exact w.off _

theorem Origin.away (o : Origin X recipe rs) (y : Allocated e (shapes recipe) rs)
    (s : m ≤ n) (l : (shapes recipe).flatten.length+m+m ≤ n) :
    Apart X (far s) := by
  intro i j t
  have b := y.small (X i) (o.subset (List.mem_ofFn.mpr ⟨i,rfl⟩))
  rw [shape_count] at b
  have g : (X i).val=n-m+j.val := congrArg Fin.val t
  omega

theorem Blueprint.finish (b : Blueprint uK E recipe) (v : Model (Bridge.turn (ints E)) a₀)
    (w : spare k e) (h : 0 < N) (t : N ≤ K) (s : m ≤ n)
    (l : (shapes recipe).flatten.length+m+m ≤ n) :
    ∃ Q c, Output uK Q (target n (ordered (shapes recipe))) ∧
      Finish h e k s E a₀ Q c (correction h (shapes recipe)) := by
  obtain ⟨rs,y⟩ := allocate e (shapes recipe) (by rw [shape_count];omega)
  obtain ⟨X,o⟩ := y.origin
  have g : (ordered (shapes recipe)).length ≤ n := by
    rw [ordered,List.length_insertionSort];omega
  obtain ⟨Q,c,z,d,⟨i⟩⟩ := y.finish v b o w h t g
  obtain ⟨x⟩ := Transport.change h v (split_positions s s (by omega)) w.extra
  obtain ⟨a⟩ := Transport.change h v (o.away y s l).symm w.extra
  refine ⟨Q,c,z,d,?_⟩
  simpa only [zero_add] using Nonempty.intro ((x.join a).join i)

theorem Arrow.determinant (p : Arrow h e P Q a b U V z) : P.det=Q.det := by
  have y := congrArg Matrix.det p.eqn
  rwa [det_mul,det_mul,p.det,p.det',one_mul,mul_one] at y

end WilliamsSSE.Paper.Transport
end
