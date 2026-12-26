import Paper.BitBias
import Paper.FibreLoss

/-! # A one-bit conditional hybrid for arbitrary fibre sizes -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
open scoped BigOperators

abbrev Dist (n i : ℕ) := Vec n → Vec i → Vec n → B → Bool
abbrev Predict (n i : ℕ) := Vec n → Vec i → Vec n → B
def succeeds (f g : Vec n → Vec n) := avg (fun x => hit (f (g (f x)) = f x))

def eligible_gap (f : Vec n → Vec n) (h : Vec n → Vec m) (t : Dist n m) :=
  avg fun x => hit (eligible f m x) * advantage (t (f x) (h x)) x

def pred (t : Dist n m) (a : Bool) (b : B) : Predict n m :=
  fun y v r => prediction a b (t y v r)

theorem choose_pred (f : Vec n → Vec n) (h : Vec n → Vec m) (t : Dist n m) :
    ∃ (a : Bool) (b : B), |eligible_gap f h t| ≤
      avg (fun x => hit (eligible f m x) * (score (pred t a b (f x) (h x)) x - 1/2)) := by
  obtain ⟨a,r⟩ := signed_abs (eligible_gap f h t)
  obtain ⟨b,q⟩ := avg_exists (fun b => avg (fun x =>
    hit (eligible f m x) * (score (pred t a b (f x) (h x)) x - 1/2)))
  refine ⟨a,b,le_trans (le_of_eq ?_) q⟩
  rw [r,eligible_gap,← avg_mul,avg_swap]
  apply avg_congr
  intro x
  unfold pred
  rw [avg_mul,bias_avg,mul_left_comm]

def winAt (f : Vec n → Vec n) (h : Vec n → Vec m) (p : Predict n m) (s : Table n k) (b : Guess k) :=
  avg (fun x => hit (eligible f m x)*hit (vote (p (f x) (h x)) s b = x))

theorem choose_table (f : Vec n → Vec n) (h : Vec n → Vec m) (p : Predict n m) {ε : ℚ}
    (a : 0 < ε) (c : (2:ℚ)*n ≤ 2^k*ε^2) :
    ∃ (s : Table n k) (z : Guess k),
      avg (fun x => hit (eligible f m x) * (score (p (f x) (h x)) x - 1/2)) ≤
      ε + 4*2^k * winAt f h p s z := by
  obtain ⟨s,l⟩ := avg_exists fun s : Table n k => avg (winAt f h p s)
  obtain ⟨z,j⟩ := avg_exists (winAt f h p s)
  refine ⟨s,z,le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (l.trans j)
    (by positivity : (0:ℚ) ≤ 4*2^k)))⟩
  unfold winAt
  have r : ∀ (t : Table n k), avg (fun z : Guess k => avg (fun x => hit (eligible f m x) *
      hit (vote (p (f x) (h x)) t z = x))) = avg (fun x => avg (fun z : Guess k =>
      hit (eligible f m x) * hit (vote (p (f x) (h x)) t z = x))) := fun _ => avg_swap _
  simp only [r]
  rw [avg_swap,← avg_mul,← avg_const (A:=Vec n) ε,← avg_add]
  apply avg_le
  intro x
  simp only [avg_mul]
  by_cases u : eligible f m x
  · simp only [hit_pos u,one_mul]
    exact score_rate _ _ a c
  simp only [hit_neg u,zero_mul,mul_zero,add_zero,a.le]

structure Choice (n i k : ℕ) where
  polarity : Bool
  forced : B
  table : Table n k
  guess : Guess k
  history : Vec i

def candidate (t : Dist n m) (q : Choice n m k) (y : Vec n) :=
  vote (pred t q.polarity q.forced y q.history) q.table q.guess

theorem conditional_bit (f : Vec n → Vec n) (h : Vec n → Vec m) (t : Dist n m)
    {ε : ℚ} (a : 0 < ε) (c : (2:ℚ)*n ≤ 2^k*ε^2) :
    ∃ q : Choice n m k, |eligible_gap f h t| ≤ ε + 8*2^k * succeeds f (candidate t q) := by
  obtain ⟨s,b,r⟩ := choose_pred f h t
  obtain ⟨d,z,w⟩ := choose_table f h (pred t s b) a c
  let g := fun y v => vote (pred t s b y v) d z
  have i := fibre_loss f h g
  obtain ⟨v,j⟩ := avg_exists (fun v => succeeds f (fun y => g y v))
  refine ⟨⟨s,b,d,z,v⟩,le_trans (r.trans w) ?_⟩
  have e : winAt f h (pred t s b) d z ≤ 2 * succeeds f (fun y => g y v) :=
    i.trans (mul_le_mul_of_nonneg_left j (by norm_num))
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left e (by positivity : (0:ℚ) ≤ 4*2^k)).trans_eq
    (by unfold candidate g; ring)

end SSEID.Hill
end
