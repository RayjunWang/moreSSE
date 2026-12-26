import Paper.PublicPlan

/-!
# Randomized tests of the entire view with public and auxiliary inputs
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Privacy
open Rates Binding Codec Protocol Game
open scoped Classical
variable {A B : ℕ → Type} {u s w : ℕ → ℕ}
variable {Q : Ports A} {R : Ports B} {G : ∀ n, Generator (level n)}

abbrev Observer (u w : ℕ → ℕ) (A : ℕ → Type) :=
  ∀ n, Given (level n) (u n) → Option (A n) → Vec (w n) → Bool

def Efficient (Q : Ports A) (F : Observer u w A) : Prop :=
  Cheap (Circuit.pair (givenBits u) (Circuit.pair (opt Q) (raw w)))
    (fun n x => F n x.1 x.2.1 x.2.2)

def evaluate (F : Observer u w A) (n : ℕ) (x : Given (level n) (u n))
    (a : Option (A n)) : ℚ :=
  avg fun r => hit (F n x a r = true)

theorem range (F : Observer u w A) (n : ℕ) (x : Given (level n) (u n))
    (a : Option (A n)) : 0 ≤ evaluate F n x a ∧ evaluate F n x a ≤ 1 :=
  avg_range fun _ => hit_bounds _

theorem evaluates (F : Observer u w A) (n : ℕ) (x : Given (level n) (u n)) :
    respect (F n x) (fun a => evaluate F n x (some a)) (evaluate F n x none) := by
  intro y
  cases y <;> rfl

def advantage [∀ n, Fintype (B n)] (V : Verifier u A B) (G : ∀ n, Generator (level n))
    (s : ℕ → ℕ) (F : Observer u w A) (n : ℕ) (x : TrueCase (level n) (u n)) : ℚ :=
  |avg (fun b => evaluate F n x.val.1 (some (realView V G s n x b))) -
    avg (fun b => evaluate F n x.val.1 (simulate V G s n x.val.1 b))|

variable [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]

def frozen (V : Verifier u A B) (F : Observer u w A) (n : ℕ)
    (x : TrueCase (level n) (u n)) : Learning (level n) where
  A := A n
  R := B n
  P := Endpoint.unpack (level n) x.val.1.1
  z := x.val.2
  valid := x.property
  V := V.plan n x.val.1
  init := V.start n x.val.1
  T := fun a => evaluate F n x.val.1 (some a)
  hT := fun _ => range _ _ _ _
  fail := evaluate F n x.val.1 none
  hf := range _ _ _ _

theorem advantage_eq (V : Verifier u A B) (F : Observer u w A) (n : ℕ)
    (x : TrueCase (level n) (u n)) :
    advantage V G s F n x = (frozen V F n x).diff (G n) (s n) := by
  rw [← Learning.diff_law]
  unfold advantage
  have h := avg_congr fun b => evaluates F n x.val.1 (simulate V G s n x.val.1 b)
  unfold evaluate
  rw [h]
  rfl

end SSEID.Circuit.Privacy
end
