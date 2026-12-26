import Paper.TransportTelescope

/-! # The pivot evaluation before the quotient -/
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

theorem recorded_at (p : Path h M (ints E) (ints J) a₀ b₀ v w) (k : N < K)
    {t : 0 < K+K} (u : Blueprint t E recipe) (b : Blueprint t J other) :
    ∃ π, Recorded h E J a₀ b₀ π (-correction h (shapes recipe)+v+correction h (shapes other)) := by
  obtain ⟨n,l,r,s,sz⟩ := (p.realizes.and ((eventually_ge_atTop (capacity recipe)).and
    ((eventually_ge_atTop (capacity other)).and (eventually_ge_atTop 4)))).exists
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have kn : spare n e := fun i => i.isLt.ne
  have mn : m ≤ n := by unfold capacity at r;omega
  have dn : d ≤ n := by unfold capacity at s;omega
  obtain ⟨P,a,x,x'⟩ := u.finish p.models.1 kn h (by omega : N ≤ K+K) mn r
  obtain ⟨Q,c,y,y'⟩ := b.finish p.models.2 kn h (by omega : N ≤ K+K) dn s
  obtain ⟨i⟩ := x'.arrow
  obtain ⟨j⟩ := y'.arrow
  obtain ⟨q⟩ := l e n kn.extra mn dn
  let f := (i.inv.join q).join j
  have g := u.matching b x y r s f.determinant
  obtain ⟨π,seen⟩ := x'.access.matches y'.access g (by omega : N < K+K)
  exact ⟨π,K,k,n,sz,e,P,Q,a,c,g,f.aligned t kn.extra x'.access.aug g,
    x'.access,y'.access,seen,f.lowered (by omega) t kn.extra x'.access.aug y'.access.aug g⟩

theorem recorded (p : Path h M (ints E) (ints J) a₀ b₀ v w) :
    ∃ π, Recorded h E J a₀ b₀ π (endpoint h E - endpoint h J + v) := by
  obtain ⟨f,c⟩ := design (show 0 < N+1+(N+1) by omega) E
  obtain ⟨g,d⟩ := design (show 0 < N+1+(N+1) by omega) J
  rw [c.evaluation h (by omega),d.evaluation h (by omega),sub_neg_eq_add,add_right_comm]
  exact recorded_at p (Nat.lt_succ_self N) c d

end WilliamsSSE.Paper.Transport
end
