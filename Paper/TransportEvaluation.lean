import Paper.TransportExponents

/-! # Evaluation from the exponents without a choice of loop extractions -/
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

def multiplicity (N : ℕ) (E : Mat m m) (i : Fin m) : ℕ → ℕ
  | 0 => 0
  | k+1 => if v : k < N then (exponent N E i ⟨k,v⟩).toNat else 0

theorem Blueprint.multiplicities (b : Blueprint (Nat.succ_pos N) E recipe) :
    multiplicity N E=frequencies recipe := by
  funext i a
  rw [frequencies]
  cases a with
  | zero =>
    rw [multiplicity,List.count_eq_zero_of_not_mem]
    exact fun m => (Nat.lt_irrefl 0) ((b i).within _ m).1
  | succ k =>
    rw [multiplicity,b.euler]
    split
    · simp [census]
    next w =>
      rw [List.count_eq_zero_of_not_mem]
      exact fun m => w (Nat.lt_of_succ_lt_succ ((b i).within _ m).2)

/-- The torus reading uses positive rotations. The basis h is their negative. -/
def endpoint (h : 0 < N) (E : Mat m m) := -crossingSum h (multiplicity N E)

theorem Blueprint.evaluation (b : Blueprint uK E recipe) (h : 0 < N) (t : N+1 ≤ K) :
    endpoint h E= -correction h (shapes recipe) := by
  obtain ⟨f,c⟩ := design (Nat.succ_pos N) E
  rw [b.cost_eq c t h,c.blocks h,crossing_lists,endpoint,c.multiplicities]

/-- A signed word, including reversed edges, evaluated with the low truncations only. -/
theorem evaluation (p : Path h M (ints E) (ints J) a₀ b₀ v w) :
    endpoint h E - endpoint h J + v - w ∈ SG.group E N := by
  obtain ⟨f,c⟩ := design (show 0 < N+1+(N+1) by omega) E
  obtain ⟨g,d⟩ := design (show 0 < N+1+(N+1) by omega) J
  rw [c.evaluation h (by omega),d.evaluation h (by omega),sub_neg_eq_add,add_right_comm]
  exact pivot_formula p (Nat.lt_succ_self N) c d

theorem signed_sum {R : Matrix (Fin m) (Fin d) ℤ}
    (c : Signed.Chain (SG.rule N) (ints E) (ints J) R w)
    (x : Model (Bridge.turn (ints E)) a₀) (h : 0 < N) :
    ∃ v, Path h M (ints E) (ints J) a₀ (Marks.cols a₀ (cm R)) v w ∧
      endpoint h E - endpoint h J + v - w ∈ SG.group E N := by
  obtain ⟨v,p⟩ := Path.chain h c x
  exact ⟨v,p,evaluation p⟩

end WilliamsSSE.Paper.Transport
end
