import Paper.TransportSimple

/-! # Reading a high positive movement at the original level -/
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

theorem Pass.result {F G : St (RingAt K)} (a : Pass e s P Q F G) (h : 0 < N) (t : N ≤ K)
    (f : push (downgrade t) F=U)
    (g : push (downgrade t) G=(encode h v).val*V)
    (p : Access E a₀ P b) :
    ∃ c, Access E a₀ Q c ∧ Nonempty (Arrow h e P Q b c U V v) := by
  obtain ⟨l,r,x,_,_,y⟩ := a
  obtain ⟨c,q,⟨j⟩⟩ := x.run p
  have z := congrArg (push (downgrade t)) y
  rw [map_mul,map_mul,f,g] at z
  simp only [← j.src,← j.dst,push_reduce] at z
  refine ⟨c,q,⟨j.toPair,j.lhs,j.rhs,j.left_lift,j.right_lift,?_⟩⟩
  rw [Character.comparison,mul_assoc (V⁻¹),z,← mul_assoc,← mul_assoc,
    (central h v (V⁻¹)).symm.eq,mul_assoc _ (V⁻¹),inv_mul_cancel,mul_one,
    mul_inv_cancel_right]

theorem zeta_drop (h : 0 < N) (a : 0 < K) (t : N ≤ K) (d : ℕ) :
    Units.map (downgrade t).toMonoidHom (zeta a d)=zeta h d := by
  apply Units.ext
  change downgrade t (zeta a d:RingAt K)=_
  by_cases g : 0 < d
  · rw [zeta_val a g,zeta_val h g,map_sub,map_one,map_pow,downgrade_tau]
  rw [zeta,zeta,dif_neg g,dif_neg g,Units.val_one,Units.val_one,map_one]

theorem term_drop (h : 0 < N) (a : 0 < K) (t : N ≤ K) (i j d : ℕ) :
    push (downgrade t) (tor i j (zeta a d))=tor i j (zeta h d) := by
  rw [tor,pushH,tor,← zeta_drop h a t d,← map_inv]
  rfl

theorem terms_drop (h : 0 < N) (a : 0 < K) (t : N ≤ K) :
    push (downgrade t) (terms a e k xs)=terms h e k xs := by
  induction xs with
  | nil => rw [terms_nil,terms_nil,map_one]
  | cons x xs ih =>
    obtain ⟨p,d⟩ := x
    rw [terms_cons,terms_cons,map_mul,term_drop h a t,ih]

end WilliamsSSE.Paper.Transport
end
