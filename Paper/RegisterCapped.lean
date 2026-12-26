import Paper.RegisterShort

/-! # Run every program with a fixed register width -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}

abbrev Feed := ℕ → ℕ → ℕ

def stack (h : ℕ → ℕ) (F : Feed) : Feed
  | 0 => h
  | j+1 => F j

def pop (F : Feed) : Feed := fun j => F (j+1)

def pages (step : (ℕ → ℕ) → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | l+1 => step (pages step l) l

def walk (s : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => s
  | l+1 => step l (walk s step l)

def Term.clipped : Term → ℕ → Feed → ℕ → ℕ
  | .input, b, _, x => min x (2^b)
  | .lit c, b, _, _ => min c (2^b)
  | .binary o u v, b, F, x => min (o.apply (u.clipped b F x) (v.clipped b F x)) (2^b)
  | .zero u v w, b, F, x =>
    if u.clipped b F x=0 then v.clipped b F x else w.clipped b F x
  | .bind u v, b, F, x => v.clipped b F (u.clipped b F x)
  | .loop u v w, b, F, x =>
    walk (v.clipped b F x) (fun i z => w.clipped b F (Nat.pair x (Nat.pair i z))) (u.clipped b F x)
  | .ask u, b, F, x => min (F 0 (u.clipped b F x)) (2^b)
  | .outer u, b, F, x => u.clipped b (pop F) x
  | .table u v w, b, F, x =>
    pages (fun H l i => w.clipped b (stack H F) (Nat.pair x (Nat.pair l i)))
      (min (u.clipped b F x) b + 1) (v.clipped b F x)

theorem Term.clipped_le (p : Term) (b : ℕ) (F : Feed) (x : ℕ) : p.clipped b F x ≤ 2^b := by
  induction p generalizing x F with
  | input | lit | binary | ask => exact min_le_right ..
  | zero u v w _ j k =>
    rw [Term.clipped]
    split
    · exact j F x
    · exact k F x
  | bind _ _ _ k => exact k _ _
  | loop u v w _ j k =>
    rw [Term.clipped]
    cases u.clipped b F x with
    | zero => exact j F x
    | succ => exact k _ _
  | outer _ j => exact j _ _
  | table _ _ _ _ _ k => exact k _ _

def Extends (E : Env) (F : Feed) : Prop :=
  ∀ j M, E[j]? = some M → ∀ k y, M k y → F j k = y

theorem Extends.push {E : Env} {F : Feed} {M : Cells} {h : ℕ → ℕ}
    (e : Extends E F) (a : ∀ k y, M k y → h k = y) : Extends (M::E) (stack h F) := by
  rintro (_|j) L u
  · have t : M = L := by simpa using u
    subst L
    exact a
  · exact e j L (by simpa using u)

theorem Extends.pop {E : Env} {F : Feed} (e : Extends E F) : Extends E.tail (Machine.pop F) := by
  intro j L h
  exact e (j+1) L (by simpa [List.getElem?_tail] using h)

end WilliamsSSE.Paper.Machine
end
