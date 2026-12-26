import Paper.TransportResidual

/-! # Existence of a finite, sorted extraction schedule -/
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

theorem peel_all (h : 0 < N) (d : ℕ) (t : 0 < d) (x : Z) (a : Edge x)
    (u : ∀ i < d, x.coeff i=0) :
    ∃ l, Lengths h d (1-reduce N x) l := by
  by_cases b : N ≤ d
  · have e : reduce N x=0 := by
      rw [Euler.zero_mod,Polynomial.X_pow_dvd_iff]
      exact fun i v => u i (v.trans_le b)
    rw [e,sub_zero]
    exact ⟨[],.nil d⟩
  by_cases z : x.coeff d=0
  · have f (i : ℕ) (w : i < d+1) : x.coeff i=0 := by
      rcases (Nat.le_of_lt_succ w).eq_or_lt with rfl|q
      · exact z
      exact u _ q
    obtain ⟨l,e⟩ := peel_all h (d+1) (by omega) x a f
    exact ⟨l,e.weak (Nat.le_succ _)⟩
  have c : 1 ≤ x.coeff d := by have := a.2 d;omega
  have g (i : ℕ) (w : i < d) : (rest N d x).coeff i=0 := by
    rw [rest_low a t c h w.le,u i w,if_neg w.ne,sub_zero]
  obtain ⟨l,e⟩ := peel_all h d t (rest N d x) (a.rest t c N) g
  have y := rest_eq h t x
  rw [y]
  refine ⟨_,.cons le_rfl t (by omega) ?_ e⟩
  intro p v
  have r : reduce N (1-p)=reduce N x := by rw [map_sub,map_one,v,← y,sub_sub_cancel]
  rw [reduce_coeff r (by omega : d<N)]
  exact c
termination_by (N-d,(x.coeff d).toNat)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  exact Prod.Lex.right _ (by rw [rest_low a t c h le_rfl,if_pos rfl];omega)

theorem lengths (h : 0 < N) (v : Valid (castM P)) (p : Fin n) :
    ∃ l, Lengths h 1 (reduce N (P p p)) l := by
  have a := legal.mp v p p
  obtain ⟨l,b⟩ := peel_all h 1 (by decide) _ a (by simpa using a.1)
  rw [Matrix.sub_apply,Matrix.one_apply,if_pos rfl,map_sub,map_one,sub_sub_cancel] at b
  exact ⟨l,b⟩

end WilliamsSSE.Paper.Transport
end
