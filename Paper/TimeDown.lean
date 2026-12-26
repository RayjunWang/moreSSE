import Paper.TimeUnary

/-! # A high-to-low pass with a certified remaining length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

def leftOver {d : X → ℕ} (y : Stage d) := d y.1-y.2.val-1

theorem leftOver_lt {d : X → ℕ} (y : Stage d) : leftOver y<d y.1 := by
  have := y.2.isLt
  unfold leftOver
  omega

abbrev down (s : List (X → ℕ)) (d : X → ℕ) (u : X → ℕ → ℕ) :=
  cells s d (fun x i => u x (d x-i))

theorem Quick.descend (v : Quick n s d) (t : Tiny n d) {u : X → ℕ → ℕ}
    (z : Quick n s (fun x => u x (d x))) (c : Small n b) (k : ∀ x i, i≤d x → u x i≤b x)
    (r : (∀ {f}, Quick n s f → Quick (n ∘ base) (down s d u) (fun y => f y.1)) →
      Quick (n ∘ base) (down s d u) (fun y => u y.1 (leftOver y+1)) →
      Quick (n ∘ base) (down s d u) leftOver → Tiny (n ∘ base) (leftOver (d:=d)) →
      Quick (n ∘ base) (down s d u) (fun y => u y.1 (leftOver y))) :
    Quick n s (fun x => u x 0) := by
  let w := fun x i => u x (d x-i)
  have start : Quick n s (fun x => w x 0) := z
  refine (v.fold t (u:=w) start c (fun x _ _ => k x _ (Nat.sub_le ..)) ?_).congr
    (fun x => by simp [w])
  intro h a i
  have small : Tiny (n ∘ base) (tick (d:=d)) := (t.after base).mono fun y => y.2.isLt.le
  have q : Quick (n ∘ base) (down s d u) leftOver :=
    ((v.inside h).small_sub i small).dec
  refine (r (fun p => p.inside h) (a.congr fun y => ?_) q
    ((t.after base).mono fun y => (leftOver_lt y).le)).congr fun y => ?_
  · unfold prev w leftOver
    have := y.2.isLt
    congr 1
    omega
  simp [after,w,leftOver,Nat.sub_sub]

end WilliamsSSE.Paper.Fast
end
