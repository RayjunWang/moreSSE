import Paper.HeadVisible

/-! # Writing only at the scanned cell -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}
variable {w : Bank k} {f : Fin (k+1)} {g : Bool}

abbrev Plan (k : ℕ) := Edit k × Edit k

def update (f : Fin (k+1)) (v : Symbol) (d : Motion) : Edit k := some (f,v,d)

def pop (f : Fin (k+1)) (v : Symbol) : Plan k :=
  if v = .blank then (none,none) else (update f .blank .left,none)

def push (f : Fin (k+1)) (u : Bool) (v : Symbol) : Plan k :=
  let a := if v = .blank then (if u then .bottom else .blank) else .digit u
  if a = .blank then (none,none) else (update f v .right,update f a .stay)

structure Works (n : ℕ) (p : Plan k) (w v : Bank k) : Prop where
  inside : Inside n (change (stored w) p.1)
  returns : change (change (stored w) p.1) p.2 = stored v

theorem Works.none (p : Inside n (stored w)) : Works n (none,none) w w := ⟨p,rfl⟩

theorem stored_at (w : Bank k) (f : Fin (k+1)) (x : ℕ) :
    stored (Function.update w f x) = Function.update (stored w) f (enc x) := by
  funext i
  by_cases p : i = f <;> simp [stored,p]

theorem pop_works (p : Inside n (stored (Function.update w f (w f/2)))) :
    Works n (pop f (view (stored w) f)) w (Function.update w f (w f/2)) := by
  rw [visible,pop]
  have e : change (stored w) (if tag (w f) = .blank then none else update f .blank .left)
      = stored (Function.update w f (w f/2)) := by
    by_cases a : w f = 0
    · simp only [if_pos (blank.mpr a)]
      rw [show w f/2 = w f by omega,Function.update_eq_self]
      rfl
    rw [if_neg (mt blank.mp a),stored_at]
    simp only [change,update,stored,enc_pop a]
  split <;> rename_i h <;> simp only [h,↓reduceIte] at e <;> exact ⟨e.symm ▸ p,e⟩

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
