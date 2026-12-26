import Paper.TransportAt

/-! # Exact cancellation of the two positive changes, including the reference bijection -/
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

theorem Follows.route {u : Moves E J} (w : Follows E J a₀ b₀ u) : Route E J a₀ b₀ := by
  obtain ⟨k,R,t,l⟩ := w
  exact ⟨k,R,t.word,l⟩

theorem AtHeight.telescope (p : Model (Bridge.turn (ints E)) a₀)
    (q : Model (Bridge.turn (ints J)) b₀)
    {g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q} {t : N < K}
    (x : AtHeight E J a₀ b₀ P Q a b g t π H)
    (d : ∀ {l : ℕ} (o : Fin l ≃ Site H (Fin n)), Stack.toll N o P Q a b=v) :
    v = Bridge.price (SG.rule N) (ints E) (ints J) a₀ b₀ + (SG.plan N).value π := by
  obtain ⟨l,o,C,D,i,j,u,w,f,r,rfl⟩ := x
  rw [← d o,Stack.toll,← i,← j,price_add _ (f.route.model p) p (r.route.model q),
    price_neg _ p (f.route.model p),price_add _ p q (r.route.model q)]
  erw [combine_value u w (neutral_value i j g t),f.value p,r.value q]
  abel

/-- A relative word in a common normalization, including the identification
of periodic points induced by the positive endpoint routes. -/
def Recorded (h : 0 < N) (E : Mat m m) (J : Mat d d) (a₀ : Fin m → M) (b₀ : Fin d → M)
    (π : Plan.Match N J E) (z : SG.Vector N) : Prop :=
  ∃ (K : ℕ) (t : N < K) (n : ℕ) (_ : 4 ≤ n) (e : Fin n ↪ ℕ)
    (P Q : Matrix (Fin n) (Fin n) Z) (a b : Fin n → M)
    (g : (reduce (K+K)).mapMatrix P=(reduce (K+K)).mapMatrix Q)
    (j : Lifts e (K+K) P Q a b),
    Access E a₀ P a ∧ Access J b₀ Q b ∧
    (∃ᶠ H in atTop, AtHeight E J a₀ b₀ P Q a b g (t.trans_le (Nat.le_add_right K K)) π H) ∧
    push (downgrade (t.le.trans (Nat.le_add_right K K))) (j.relative (h.trans (t.trans_le (Nat.le_add_right K K)))) = (encode h z).val

theorem Recorded.intrinsic (w : Recorded h E J a₀ b₀ π z) :
    z = Bridge.price (SG.rule N) (ints E) (ints J) a₀ b₀ + (SG.plan N).value π := by
  obtain ⟨K,t,n,sz,e,P,Q,a,b,g,j,p,q,l,v⟩ := w
  obtain ⟨H,x,d⟩ := l.and_eventually (Layers.comparison h t p.aug q.aug p.model q.model
    (by simpa using sz) j) |>.exists
  apply x.telescope p.start q.start
  intro l o
  exact (encode_bijective h).1 (Subtype.ext ((d o).trans v))

end WilliamsSSE.Paper.Transport
end
