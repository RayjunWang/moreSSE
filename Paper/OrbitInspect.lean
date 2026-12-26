import Paper.OrbitScalar
import Paper.OrbitRank

/-! # Selecting all data of the scalar decision from a prescribed finite horizon -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}
variable {f : ℕ → ℝ}

def inspect (f : ℕ → ℝ) (d : ℕ) :=
  Pass f (fit (diff f) (scan (diff f) d))

theorem inspect_iff (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (q : 0 ≤ A) (g : Seed (diff f) l.length A) (e : Kills (l++r) (diff f))
    (t : Rising f N) : inspect f (l++r).length ↔ ∃ n ≥ N, 0 < f n :=
  scalar h p s q g e e.read.1 t

def Agrees (x y : Seq) (d : ℕ) := ∀ i < d, x i = y i

theorem Agrees.hankel_eq (p : Agrees x y (2*d)) (w : k ≤ d) : hankel x k = hankel y k := by
  ext i j
  exact p _ (by omega)

theorem Agrees.scan_eq (p : Agrees x y (2*d)) : scan x d = scan y d := by
  unfold scan
  congr 1
  apply filter_congr
  intro i hi
  have w : i ≤ d := by simpa using mem_range.mp hi
  rw [p.hankel_eq w]

theorem Agrees.companion_eq (p : Agrees x y (2*d)) (w : k ≤ d) :
    companion x k = companion y k := by
  have j : hankel (fun i => x (1+i)) k = hankel (fun i => y (1+i)) k := by
    ext i j
    exact p _ (by omega)
  rw [companion,companion,p.hankel_eq w,j]

theorem Agrees.fit_eq (p : Agrees x y (2*d)) (w : k ≤ d) : fit x k = fit y k := by
  have t : slice x k k = slice y k k := by
    funext i
    exact p _ (by omega)
  rw [fit,fit,coordinates,coordinates,t,p.hankel_eq w]

end WilliamsSSE.Paper.Orbit
end
