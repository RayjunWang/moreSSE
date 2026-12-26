import Paper.PeriodMod

/-! # A bounded counter for the two lists in every periodic statistic -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Counting
open Williams.StationaryTriangles WilliamsSSE.LocalTest WilliamsSSE.Patterns

variable {N m n d : ℕ}
abbrev Record (N m n : ℕ) :=
  Fin m × Fin m × Fin n × Fin (2^bits N) × Fin (2^bits N)

abbrev Records (N m n d : ℕ) := Fin d ⊕ Fin d → Record N m n

variable (N : ℕ) (P : Rect m n) (Q : Rect n m)

abbrev FullEdge := Edge (reduce (index N) P) (reduce (index N) Q)

def save (e : FullEdge N P Q) : Record N m n :=
  (e.src,e.dst,e.mid,⟨e.a,e.ha.trans (size N P _ _)⟩,⟨e.b,e.hb.trans (size N Q _ _)⟩)

def valid (z : Record N m n) : Prop :=
  z.2.2.2.1.val < reduce (index N) P z.1 z.2.2.1 ∧
  z.2.2.2.2.val < reduce (index N) Q z.2.2.1 z.2.1

def read (z : Record N m n) (h : valid N P Q z) : FullEdge N P Q :=
  ⟨z.1,z.2.2.1,z.2.1,z.2.2.2.1,z.2.2.2.2,h.1,h.2⟩

theorem saved (e : FullEdge N P Q) : valid N P Q (save N P Q e) := ⟨e.ha,e.hb⟩

theorem save_injective : Function.Injective (save N P Q) := by
  intro x y e
  suffices ∀ (a b : Record N m n) (h : valid N P Q a) (k : valid N P Q b),
      a=b → read N P Q a h = read N P Q b k from
    this _ _ (saved N P Q x) (saved N P Q y) e
  rintro _ _ _ _ rfl
  rfl

open Classical in
def contribution (d : ℕ) [NeZero d] (z : Records N m n d) : SG.Vector N :=
  if h : ∀ i, valid N P Q (z i) then
    (Periods.statistic (SG.rotation N d) (SG.sign N d)).value (fun i => read N P Q (z i) (h i))
  else 0

theorem enumeration (d : ℕ) [NeZero d] :
    total (Periods.statistic (SG.rotation N d) (SG.sign N d))
        (reduce (index N) P) (reduce (index N) Q) =
      ∑ z : Records N m n d, contribution N P Q d z := by
  classical
  unfold total
  refine Fintype.sum_of_injective
    (fun z : Fin d ⊕ Fin d → FullEdge N P Q => save N P Q ∘ z) ?_ _ _ ?_ ?_
  · exact fun x y e => funext fun i => save_injective N P Q (congrFun e i)
  · intro z hz
    apply dif_neg
    intro h
    exact hz ⟨fun i => read N P Q _ (h i),rfl⟩
  · intro z
    rw [contribution]
    split
    · rfl
    · rename_i h
      exact (h (fun i => saved N P Q (z i))).elim

theorem evaluation :
    (SG.rule N).cost P Q =
      ∑ i : Fin N, ∑ z : Records N m n (i.val+1), contribution N P Q (i.val+1) z := by
  rw [patterns]
  exact Finset.sum_congr rfl (fun i _ => enumeration ..)

def fields (N m n : ℕ) := 2*m+n+2*bits N
def counter (N m n : ℕ) := 2*N*fields N m n

theorem record_size (m n : ℕ) :
    Fintype.card (Record N m n) ≤ 2^fields N m n := by
  simp only [Record,Fintype.card_prod,Fintype.card_fin]
  rw [fields,show 2*m+n+2*bits N = m+(m+(n+(bits N+bits N))) by omega]
  simp only [pow_add]
  have h (i : ℕ) : i ≤ 2^i := Nat.lt_two_pow_self.le
  exact Nat.mul_le_mul (h _) (Nat.mul_le_mul (h _) (Nat.mul_le_mul (h _) le_rfl))

theorem counter_size (m n : ℕ) (hd : d ≤ N) :
    Fintype.card (Records N m n d) ≤ 2^counter N m n := by
  unfold Records
  rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,counter,
    mul_comm (2*N),pow_mul]
  exact (Nat.pow_le_pow_left (record_size N m n) _).trans
    (Nat.pow_le_pow_right (by positivity) (by omega))

end WilliamsSSE.Paper.Counting
end
