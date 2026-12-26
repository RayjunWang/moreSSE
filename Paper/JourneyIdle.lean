import Paper.JourneyTrip

/-! # Interpreting a repeated state as an identity factorization -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}
open WilliamsSSE.Signed (Chain)
variable {N s : ℕ} {A : Board m} {B : Board n} {C : Board r}
  {P : Pivot.Z m n} {Q : Pivot.Z n m} {U : Pivot.Z n r} {V : Pivot.Z r n}
  {x y z w : SG.Vector N}
open Finset
variable {v : ℕ → Point m b}

def fwd (i j : Point m b) := if i=j then (1:Board m) else first j
def rev (i j : Point m b) := if i=j then dest i else last j

theorem factor {i j : Point m b} (e : Search.Next (Edge False) i j) :
    dest i = fwd i j * rev i j ∧ dest j = rev i j * fwd i j := by
  by_cases h : i=j
  · subst j
    simp [fwd,rev]
  rw [fwd,rev,if_neg h,if_neg h]
  exact ⟨(e.resolve_left h).1,rfl⟩

def north (v : ℕ → Point m b) (k : ℕ) := fwd (v k) (v (k+1))
def south (v : ℕ → Point m b) (k : ℕ) := rev (v k) (v (k+1))
def forward (v : ℕ → Point m b) (k : ℕ) := Machine.word (north v) 0 k
def reverse (v : ℕ → Point m b) (k : ℕ) :=
  (Machine.word (fun l => (south v l)ᵀ) 0 k)ᵀ
def bill (N : ℕ) (u w : ℕ → Board m) (k : ℕ) :=
  ∑ i ∈ range k, (SG.rule N).cost (u i) (w i)

theorem iterate (h : ∀ i < k, Search.Next (Edge False) (v i) (v (i+1))) :
    Trip (dest (v 0)) (dest (v k)) (forward v k) (reverse v k)
      (bill N (north v) (south v) k) (bill N (south v) (north v) k) k := by
  induction k with
  | zero =>
    simpa only [forward,reverse,bill,word_zero,transpose_one,range_zero,sum_empty]
      using Trip.one (N:=N) (dest (v 0))
  | succ k ih =>
    obtain ⟨a,c⟩ := factor (h k (Nat.lt_succ_self k))
    have u := (ih (fun i t => h i (by omega))).join (Trip.step a c)
    rw [add_comm ((SG.rule N).cost (rev _ _) (fwd _ _))] at u
    simpa only [forward,reverse,Machine.word_succ,zero_add,transpose_mul,transpose_transpose,
      bill,sum_range_succ,north,south] using u

end Journey

end WilliamsSSE.Paper.Machine
end
