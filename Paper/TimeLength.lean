import Paper.TimeShifts
import Mathlib.Data.Nat.Size

/-! # Counting binary digits by a destructive scan -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem small_size (h : Small n f) : Tiny n (fun x => (f x).size) := by
  obtain ⟨b,v,k⟩ := widthBound h
  exact v.mono fun x => Nat.size_le.mpr (k x)

theorem Work.measure (v : Small n f) (h : Safe n s) :
    Work n (f::(fun _ => 0)::s) ((fun _ => 0)::(fun x => (f x).size)::s) := by
  let d := fun x => (f x).size
  let g := fun y : Stage d => f (base y)/2^tick y
  have r : Tiny n d := small_size v
  have z := ((Work.halve (n ∘ base) g (tick::s.map (· ∘ base))).thenDo
    ((Work.inc (tick_bound r.small) (h.extend base)).under _))
  apply Work.loop r z (fun x i => f x/2^i::i::atX s x)
  · intro x
    simp
  · intro x
    simp [d,Nat.div_eq_of_lt (Nat.lt_size_self _)]
  · exact fun _ => rfl
  · intro y
    change f y.1/2^y.2.val≠0
    exact Nat.ne_of_gt (Nat.div_pos (Nat.lt_size.mp y.2.isLt) (Nat.pow_pos (by decide)))
  · intro y
    simp [atX,g,base,tick,Function.comp_def]
  · intro y
    simp [atX,g,base,tick,Function.comp_def,Nat.div_div_eq_div_mul,pow_succ]

theorem Quick.size (v : Quick n s f) : Quick n s (fun x => (f x).size) := by
  have b := (small_size v.bound).small
  refine ⟨b,fun h => ?_⟩
  have i := (Work.insert h).thenDo ((v.next _).run (h.cons (.const _)))
  exact (i.thenDo (Work.measure v.bound h)).thenDo (Work.free (h.cons b))

end WilliamsSSE.Paper.Fast
end
