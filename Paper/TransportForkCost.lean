import Paper.TransportForkClear
import Paper.TriangleLoop

/-! # The order of the two factors matters, and their relative charge is zero -/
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

theorem fork_cost {i j k : ℕ} {A B : Rˣ} {x y : R}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : (A:R)=1-x) (w : ↑(A*B)+y=(A:R)) :
    (root j i (-y*(↑(A⁻¹):R)))⁻¹ * root i j (-1) * tor i k (A*B)=
    tor i k A * tor j k B * (root i j (-x*(↑(A⁻¹):R)) * (root i j (-1)*root j i y)) := by
  have t := TriangleSymbol.loop ij ik jk A B x y u w
  rw [rneg ij.symm y] at t
  rw [rneg ij 1] at t ⊢
  have g := congrArg (fun z => (root j i (-y*(↑(A⁻¹):R)))⁻¹ * z *
    ((root i j (1:R))⁻¹ * root j i y)) t
  group at g ⊢
  exact g

theorem fork_pass (h : 0 < N) (v : Valid (castM P)) (r : Can P p p x)
    (b : Isolated (reduce N) P p) (z : EmptySlot P q)
    (ne : p ≠ q) (pk : e p ≠ k) (qk : e q ≠ k)
    (a : (a':RingAt N)=1-reduce N x) :
    Valid (castM (detach N P p q x)) ∧
    Pass e [p,q] P (detach N P p q x) (pivot N k e P p)
      (tor (e p) k a' * pivot N k e (detach N P p q x) q) := by
  have f := fork_move b z ne r e
  obtain ⟨d,g⟩ := fork_clear h v r ne a e
  let B := seriesUnit _ (pivot_aug h d q)
  have c : reduce N (P p p)=↑(a'*B) := detach_residue h v r ne a
  have y : reduce N (detach N P p q x q q)=(B:RingAt N) := rfl
  rw [pivot_as h v c,pivot_as h d y]
  have ip (t : RingAt N) : Inside e [p,q] (root (e p) (e q) t) :=
    Inside.elem e (by simp) (by simp) ne t
  have iq (t : RingAt N) : Inside e [p,q] (root (e q) (e p) t) :=
    Inside.elem e (by simp) (by simp) ne.symm t
  refine ⟨d,_,_,f.join g,(iq _).inv.mul (ip _),(ip _).mul ((ip _).mul (iq _)),?_⟩
  exact fork_cost (e.injective.ne ne) pk qk a (factor_relation c a)

end WilliamsSSE.Paper.Transport
end
