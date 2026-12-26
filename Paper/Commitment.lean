import Paper.Average
import Paper.Residual

/-!
# Session-wide binding and the two changes of pad

The probability space of an honest verifier string is uniform. The hiding
inequality fixes the string arbitrarily and exhibits both distinguishing tests.
-/
set_option autoImplicit false
namespace SSEID.Binding

open Game
open scoped Classical

variable {L k t : ℕ}

theorem toe_uniform (m : Vec L) (h : m ≠ 0) (T : Vec k → ℚ) :
    avg (fun D => T (toe D m)) = avg T := by
  let f (x : Vec k × Vec (L-1)) := T x.1
  calc
    _ = avg f := avg_equiv (imageEquiv k m h) _ f (fun _ => rfl)
    _ = _ := by
      rw [avg_pair]
      exact avg_congr (fun a => avg_const (A:=Vec (L-1)) (T a))

theorem bad_probability (L : ℕ) (G : Vec t → Vec k) (hL : 0 < L) (hk : k = L+3*t) :
    avg (fun D => hit (Bad L G D)) < (1 / 2 : ℚ)^t := by
  rw [avg_hit, one_div, inv_pow, ← one_div]
  have hu : (0 : ℚ) < Fintype.card (Vec (k+L-1)) := by
    exact_mod_cast Fintype.card_pos
  rw [div_lt_div_iff₀ hu (by positivity), one_mul]
  exact_mod_cast bad_strict L G hL hk

def advantage (G : Vec t → Vec k) (T : Vec k → ℚ) :=
  |avg (fun s => T (G s)) - avg T|

def shifted (r : Vec k) (T : Vec k → ℚ) (pad : Vec k) := T (pad + r)

theorem uniform (r : Vec k) (T : Vec k → ℚ) :
    avg (shifted r T) = avg T := avg_perm (Equiv.addRight r) T

theorem hiding_gap (G : Vec t → Vec k) (D : Vec (k+L-1)) (m m' : Vec L)
    (T : Vec k → ℚ) :
    |avg (fun s => T (commit G D m s)) - avg (fun s => T (commit G D m' s))| ≤
      advantage G (shifted (toe D m) T) + advantage G (shifted (toe D m') T) := by
  unfold advantage
  rw [uniform,uniform,abs_sub_comm (avg (fun s => shifted (toe D m') T (G s))) (avg T)]
  exact abs_sub_le _ (avg T) _

end SSEID.Binding

namespace SSEID.Protocol

open Codec Binding Game
open scoped Classical

abbrev Seed (p : Params) := Vec p.tau
abbrev Pad (p : Params) := Vec p.k
abbrev Generator (p : Params) := Seed p → Pad p
abbrev VerifierString (p : Params) := Vec (p.k+p.viewBits-1)

def commitment (p : Params) (G : Generator p) (D : VerifierString p)
    (v : View p) (s : Seed p) : Pad p := commit G D (view p v) s

theorem session_binding (p : Params) (G : Generator p) :
    avg (fun D => hit (Bad p.viewBits G D)) < (1/2:ℚ)^p.tau :=
  bad_probability _ _ p.view_pos rfl

theorem view_unique (p : Params) (G : Generator p) (D : VerifierString p)
    (hD : ¬Bad p.viewBits G D) {v v' : View p} {s s' : Seed p}
    (he : commitment p G D v s = commitment p G D v' s') : v = v' :=
  (view p).injective (binding hD _ _ _ _ he)

end SSEID.Protocol
