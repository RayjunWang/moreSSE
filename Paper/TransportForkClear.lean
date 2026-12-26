import Paper.TransportForkScalar

/-! # The two shears which separate an extracted loop -/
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

theorem pivot_inverse (h : 0 < N) (v : Valid (castM P))
    (t : reduce N (P p p)=(a':RingAt N)) :
    recip (reduce N (P p p)) = ↑a'⁻¹ := by
  have g := reciprocal (pivot_aug h v p)
  rw [t] at g
  calc
    _ = (↑a'⁻¹*(a':RingAt N))*recip (reduce N (P p p)) := by rw [Units.inv_mul,one_mul]
    _ = _ := by rw [t,mul_assoc,g,mul_one]

theorem pivot_as (h : 0 < N) (v : Valid (castM P))
    (t : reduce N (P p p)=(a':RingAt N)) :
    pivot N k e P p=tor (e p) k a' := by
  rw [pivot,pivot_inverse h v t,t]
  rfl

theorem two_shears (h : 0 < N) (v : Valid (castM P)) (ne : p ≠ q)
    (t : reduce N (P p p)=(a':RingAt N)) (e : Fin n ↪ ℕ) :
    Valid (castM (separate N P p [q])) ∧
    Motion e P (separate N P p [q]) (root (e q) (e p) (reduce N (P q p)*(↑(a'⁻¹):RingAt N)))⁻¹
      (root (e p) (e q) (reduce N (P p q)*(↑(a'⁻¹):RingAt N))) := by
  have u := pivot_inverse h v t
  have g := separation (e:=e) (N:=N) (p:=p) (s:=[q]) v (by simp [ne]) (by simp)
    (f:=fun _ => reduce N (P q p)*(↑(a'⁻¹):RingAt N)) (g:=fun _ => reduce N (P p q)*(↑(a'⁻¹):RingAt N))
    (by simp [u]) (by simp [u])
  rw [List.map_singleton,Roots.row_cons _ (e.injective.ne ne.symm),Roots.col,Roots.col,
    mul_one,Roots.row,Roots.col,inv_one,one_mul] at g
  exact g

theorem fork_clear (h : 0 < N) (v : Valid (castM P)) (r : Can P p p x) (ne : p ≠ q)
    (a : (a':RingAt N)=1-reduce N x) (e : Fin n ↪ ℕ) :
    Valid (castM (detach N P p q x)) ∧
    Motion e (fork P p q x) (detach N P p q x)
      (root (e q) (e p) (-reduce N ((1-P) p p-x)*(↑(a'⁻¹):RingAt N)))⁻¹
      (root (e p) (e q) (-reduce N x*(↑(a'⁻¹):RingAt N))) := by
  obtain ⟨l,b,c,_⟩ := fork_block (P:=P) (x:=x) ne
  have g := two_shears h (fork_valid v r q) ne (a':=a')
    (by rw [l,map_sub,map_one,a]) e
  rw [b,c,map_neg,map_neg] at g
  exact g

end WilliamsSSE.Paper.Transport
end
