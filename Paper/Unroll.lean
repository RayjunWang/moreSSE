import Paper.Ports

/-!
# Sequential reuse of polynomially many intermediate values

Step j takes the initial wires and state j for free, and builds state
j+1. Each step has its own gates. The proof is valid on the actual
input domain without requiring the step to work on unreachable states.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates
open scoped Classical

theorem Builds.unroll {X : Type} {S : Code X} (T : ℕ → Code X) {a b : ℕ}
    (h : Builds S (T 0) a) (m : ℕ)
    (k : ∀ i < m, Builds (S ∪ T i) (T (i+1)) b) :
    Builds S (T m) (a+m*b) := by
  induction m with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact ((ih (fun i hi => k i (by omega))).continueWith
      (k n (by omega))).out Set.subset_union_right

variable {A B C : ℕ → Type} {S : Ports A} {Q : Ports B} {T : Ports C}
variable {m : ℕ → ℕ}

def atStep (S : Ports A) (Q : Ports B) (f : ∀ n, ℕ → A n → B n) (i : ℕ → ℕ) :
    Ports A := fun n => S n ∪ read (f n (i n)) (Q n)

theorem Easy.unroll (T : ∀ n, ℕ → Code (A n)) (hm : Poly m)
    (h : Easy S (fun n => T n 0))
    (k : ∀ i : ℕ → ℕ, (∀ n, i n ≤ m n) →
      Easy (fun n => S n ∪ T n (i n)) (fun n => T n (i n + 1))) :
    Easy S (fun n => T n (m n)) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hk⟩ := together
    (fun n (i : Fin (m n+1)) => S n ∪ T n i.val)
    (fun n i => T n (i.val+1)) (fun i => k (fun n => (i n).val) fun n => Nat.le_of_lt_succ (i n).isLt)
  exact ⟨_,ha.add (hm.mul hb),fun n => Builds.unroll (T n) (he n) (m n)
    fun i hi => hk n ⟨i,by omega⟩⟩

theorem Gets.unroll (f : ∀ n, ℕ → A n → B n) (hm : Poly m)
    (h : Gets S Q (fun n => f n 0))
    (k : ∀ i : ℕ → ℕ, (∀ n, i n ≤ m n) →
      Gets (atStep S Q f i) Q (fun n => f n (i n + 1))) :
    Gets S Q (fun n => f n (m n)) :=
  Easy.unroll (fun n j => read (f n j) (Q n)) hm h k

theorem Gets.reuse {f : ∀ n, ℕ → A n → B n} {i : ℕ → ℕ}
    {u : ∀ n, A n → C n} (h : Gets S T u) :
    Gets (atStep S Q f i) T u :=
  h.during (Easy.given fun _ => Set.subset_union_left)

theorem Gets.prev {f : ∀ n, ℕ → A n → B n} {i : ℕ → ℕ} :
    Gets (atStep S Q f i) Q (fun n => f n (i n)) :=
  by_wire fun _ => Set.subset_union_right

theorem Easy.keep {f : ∀ n, ℕ → A n → B n} {i : ℕ → ℕ} :
    Easy (atStep S Q f i) S := given fun _ => Set.subset_union_left

theorem Cheap.during {S' : Ports A} {u : ∀ n, A n → Bool} (h : Cheap S u)
    (k : Easy S' S) : Cheap S' u := k.seq h

theorem Test.during {S' : Ports A} {P : ∀ n, A n → Prop} (h : Test S P)
    (k : Easy S' S) : Test S' P := Cheap.during h k

theorem Cheap.unroll (f : ∀ n, ℕ → A n → Bool) (hm : Poly m)
    (h : Cheap S (fun n => f n 0))
    (k : ∀ i : ℕ → ℕ, (∀ n, i n ≤ m n) →
      Cheap (fun n => S n ∪ single (f n (i n))) (fun n => f n (i n + 1))) :
    Cheap S (fun n => f n (m n)) :=
  Easy.unroll (fun n j => single (f n j)) hm h k

theorem Cheap.prev {f : ∀ n, A n → Bool} :
    Cheap (fun n => S n ∪ single (f n)) f := input fun _ => .inr rfl

theorem Cheap.congr {f g : ∀ n, A n → Bool} (h : Cheap S f) (he : ∀ n x, f n x = g n x) :
    Cheap S g :=
  (show f = g from funext fun n => funext (he n)) ▸ h

theorem Test.congr {P Q : ∀ n, A n → Prop} (h : Test S P)
    (he : ∀ n x, P n x ↔ Q n x) : Test S Q :=
  (show P = Q from funext fun n => funext fun x => propext (he n x)) ▸ h

end SSEID.Circuit
end
