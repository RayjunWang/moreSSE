import Paper.TransportForkBlock

/-! # Exact scalar quotient after detachment -/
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

theorem detach_all (h : 0 < N) (v : Valid (castM P)) (all : ∀ i, Isolated (reduce N) P i)
    (r : Can P p p x) (ne : p ≠ q) : ∀ i, Isolated (reduce N) (detach N P p q x) i := by
  have z := fork_valid v r q
  have a : ∀ i ∉ [p,q], Isolated (reduce N) (fork P p q x) i := by
    intro i t
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at t
    exact fork_isolated (all i) ne t.1 t.2
  have g : Isolated (reduce N) (detach N P p q x) p :=
    isolated_pivot h z (by simp [ne]) a
  have b (i : Fin n) (w : i ≠ p) (t : i ≠ q) :
      Isolated (reduce N) (detach N P p q x) i :=
    (a i (by simp [w,t])).separate w (by simp [t]) N
  intro i
  by_cases w : i=p
  · subst i;exact g
  by_cases t : i=q
  · subst i
    intro j u
    by_cases y : j=p
    · subst j; exact (g _ ne).symm
    exact ((b j y (Ne.symm u)) q (Ne.symm u)).symm
  exact b _ w t

theorem detach_value (h : 0 < N) (v : Valid (castM P)) (r : Can P p p x) (ne : p ≠ q) :
    (1-reduce N x)*reduce N (detach N P p q x q q)=reduce N (P p p) := by
  obtain ⟨l,b,c,d⟩ := fork_block (P:=P) (x:=x) ne
  have t := pivot_aug h (fork_valid v r q) p
  rw [l,map_sub,map_one] at t
  have u := reciprocal t
  rw [detach,separate_inner h (fork_valid v r q) (by simp [ne]) (by simp) (by simp),
    l,b,c,d,Matrix.sub_apply,Matrix.one_apply,if_pos rfl]
  simp only [map_sub,map_one,map_neg]
  linear_combination ((1 - reduce N (P p p) - reduce N x)*(-reduce N x))*u

theorem detach_residue (h : 0 < N) (v : Valid (castM P)) (r : Can P p p x) (ne : p ≠ q)
    (a : (a':RingAt N)=1-reduce N x) :
    reduce N (P p p) = ↑a' * reduce N (detach N P p q x q q) := by
  rw [a,detach_value h v r ne]

theorem factor_relation (w : reduce N (P p p) = ↑(a'*b'))
    (a : (a':RingAt N)=1-reduce N x) :
    ↑(a'*b')+reduce N ((1-P) p p - x)=(a':RingAt N) := by
  rw [← w,a,Matrix.sub_apply,Matrix.one_apply,if_pos rfl,map_sub,map_sub,map_one]
  ring

end WilliamsSSE.Paper.Transport
end
