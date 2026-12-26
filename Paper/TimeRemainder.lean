import Paper.TimeEuclidInvariant

/-! # Two Euclidean steps halve the active entry -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset
namespace ColumnBasis
variable {r m l k t j D : ℕ}
variable {C : Wide r m} {B : Pivot.Z r m} {p : Fin r} {v : Fin (r+m)}

def tick (D : ℕ) (C : Wide r m) (p : Fin r) (v : Fin (r+m)) :=
  if C p v = 0 then C else exchange D C p v

theorem Live.tick (s : Live D p C) (e : p.val < v.val) :
    Live D p (tick D C p v) := by
  unfold ColumnBasis.tick
  split
  · exact s
  next q => exact s.exchange e q

theorem tick_span (s : Live D p C) (e : p.val < v.val) :
    lattice (tick D C p v) = lattice C := by
  unfold tick
  split
  · rfl
  next q => exact exchange_span s.keep (by intro z;subst v;exact lt_irrefl _ e) q

theorem tick_other (D : ℕ) (C : Wide r m) {j : Fin (r+m)}
    (a : p.val < j.val) (b : j≠v) (i : Fin r) :
    tick D C p v i j = C i j := by
  unfold tick
  split
  · rfl
  exact congrFun (exchange_other D C (by intro q;subst j;exact lt_irrefl _ a) b) i

theorem second_mod {a b : ℤ} (e : 0<b) :
    2*(b % (a % b)) ≤ b ∨ a%b=0 := by
  by_cases t : a%b=0
  · exact Or.inr t
  left
  have h := Int.emod_nonneg a e.ne'
  have g := Int.emod_lt_of_pos a e
  have z := Int.emod_lt_of_pos b (show 0<a%b by omega)
  by_cases q : 2*(a%b) ≤ b
  · omega
  rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

def twice (D : ℕ) (C : Wide r m) (p : Fin r) (v : Fin (r+m)) :=
  tick D (tick D C p v) p v

theorem halves (s : Live D p C) (e : p.val < v.val) :
    2 * twice D C p v p v ≤ C p v := by
  by_cases z : C p v = 0
  · simp [twice,tick,z]
  have q := s.box p v
  have g : 0 < C p v := by omega
  have h : tick D C p v p v = C p (slot m p) % C p v := by
    rw [tick,if_neg z,exchange_row D C e]
  have t : tick D C p v p (slot m p) = C p v := by
    rw [tick,if_neg z]
    exact congrFun (exchange_pivot D C p v) p
  rw [twice,tick]
  split
  next y => rw [y];omega
  next y =>
    rw [exchange_row D _ e,t,h]
    exact (second_mod g).resolve_right (h ▸ y)

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
