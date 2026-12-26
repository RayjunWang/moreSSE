import Paper.TriangleLoop

/-! # Inversions of an ordered list of torus slots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sorting
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R M : Type} [CommRing R] [AddCommMonoid M]

abbrev Slot := ℕ × ℕ
abbrev byLength (x y : Slot) := x.2 ≤ y.2
instance : Std.Total byLength := ⟨fun x y => le_total x.2 y.2⟩
instance : IsTrans Slot byLength := ⟨fun _ _ _ => Nat.le_trans⟩

def charge (c : ℕ → ℕ → M) (x y : Slot) : M :=
  if byLength x y then 0 else c x.2 y.2

def row (c : ℕ → ℕ → M) (x : Slot) (l : List Slot) : M :=
  (l.map (charge c x)).sum

theorem row_cons (c : ℕ → ℕ → M) (x y : Slot) (l : List Slot) :
    row c x (y::l) = charge c x y + row c x l := by simp [row]

theorem row_zero (c : ℕ → ℕ → M) (x : Slot) {l : List Slot}
    (h : ∀ y ∈ l, byLength x y) : row c x l=0 := by
  induction l with
  | nil => simp [row]
  | cons y l ih =>
    rw [row_cons,charge,if_pos (h y (by simp)),zero_add]
    exact ih fun z e => h z (List.mem_cons_of_mem _ e)

def cost (c : ℕ → ℕ → M) : List Slot → M
  | [] => 0
  | x :: l => row c x l + cost c l

theorem free (c : ℕ → ℕ → M) {l : List Slot}
    (h : l.Pairwise byLength) : cost c l=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rw [cost,row_zero c x h.1,ih h.2,zero_add]

structure Reading (R M : Type) [CommRing R] [AddCommMonoid M] where
  scale : ℕ → Rˣ
  pair : ℕ → ℕ → M
  out : M → St R
  empty : out 0=1
  combine : ∀ a b, out (a+b)=out a * out b
  central : ∀ a z, Commute (out a) z
  matchesPair : ∀ a b, out (pair a b)=brace (scale a) (scale b)

namespace Reading
variable (r : Reading R M) (k : ℕ)
def term (x : Slot) := tor x.1 k (r.scale x.2)
def word (l : List Slot) := (l.map (r.term k)).prod
theorem cons (x : Slot) (l : List Slot) : r.word k (x::l)=r.term k x*r.word k l := by
  simp [word]

theorem cross {x y : Slot} (xy : x.1 ≠ y.1) (xk : x.1 ≠ k) (yk : y.1 ≠ k) :
    r.term k x * r.term k y=r.out (r.pair x.2 y.2)*(r.term k y * r.term k x) := by
  rw [r.matchesPair]
  exact swap_last xy xk yk _ _
end Reading

end WilliamsSSE.Paper.Sorting
end
