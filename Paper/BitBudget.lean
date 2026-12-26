import Paper.Concentration
import Paper.FibreWeights

/-! # Bit budgets chosen without access to the sampled preimages -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable (f : Vec n → Vec n)

abbrev Stage (n : ℕ) := Fin (n+2)
abbrev Ix (n : ℕ) := Fin (trials (n+3))
abbrev Rows (n : ℕ) := Ix n → Vec n

def initialWidth := width (n+3) (first f)
def laterWidth (i : Stage n) := width (n+3) (more f i)
def payload := initialWidth f + ∑ i, laterWidth f i

theorem dist_le (u : X → ℕ) [Nonempty X] (h : ∀ x, u x ≤ k) :
    width n u ≤ trials n * k := by
  have b := mul_le_mul_of_nonneg_left (weight_bounds u h).2
    (by positivity : (0:ℚ) ≤ trials n)
  apply (Nat.sub_le _ _).trans
  refine le_trans (Nat.floor_mono b) ?_
  rw [← Nat.cast_mul,Nat.floor_natCast]

theorem initial_upper : initialWidth f ≤ trials (n+3) * n :=
  dist_le _ (fun _ => Nat.sub_le _ _)

theorem later_upper (i : Stage n) : laterWidth f i ≤ trials (n+3) := by
  simpa only [laterWidth,mul_one] using (dist_le (n:=n+3) (more f i) (more_le f i))

theorem budget (u : X → ℕ) :
    (trials n:ℚ) * weight u ≤ width n u + (64 * (n:ℚ)^4 + 1) := by
  let r := (trials n:ℚ) * weight u
  have p : ⌊r⌋₊ ≤ width n u + 64*n^4 := by unfold width; change ⌊r⌋₊ ≤ ⌊r⌋₊ - _ + _; omega
  have q : (⌊r⌋₊:ℚ) ≤ (width n u:ℚ)+64*(n:ℚ)^4 := by exact_mod_cast p
  have h := Nat.lt_floor_add_one r
  change r ≤ _
  linarith

theorem expected_total :
    (n:ℚ)+1 ≤ weight (first f) + ∑ i, weight (more f i) := by
  unfold weight
  rw [← avg_sum (fun x i => (more f i x:ℚ)),← avg_add,← avg_const (A:=Vec n) ((n:ℚ)+1)]
  exact avg_le fun x => by exact_mod_cast weight_lower f x

theorem budget_limit (r : ℕ) (hr : 1 ≤ r) :
    r * (64*r^4+1) + 1 ≤ trials r := by
  have a : r ≤ r^5 := Nat.le_self_pow (by decide) r
  unfold trials
  rw [mul_add,mul_one,← mul_assoc,mul_comm r 64,mul_assoc,← pow_succ',show 4+1=5 by rfl]
  omega

theorem payload_lower : trials (n+3)*n+1 ≤ payload f := by
  let r := n+3
  let c := 64 * (r:ℚ)^4+1
  have a := mul_le_mul_of_nonneg_left (expected_total f) (by positivity : (0:ℚ) ≤ trials r)
  rw [mul_add,mul_add,mul_sum] at a
  have j := sum_le_sum (s:=univ) (fun i _ => budget (n:=r) (more f i))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at j
  have b := a.trans (add_le_add (budget (n:=r) (first f)) j)
  have d : (r:ℚ)*c+1 ≤ trials r := by
    unfold c
    exact_mod_cast budget_limit r (by unfold r;omega)
  have e : (r:ℚ) = ((n+2:ℕ):ℚ) + 1 := by unfold r; push_cast; ring
  have w : (trials r:ℚ) * n + 1 ≤ payload f := by
    simp only [payload,initialWidth,laterWidth,Nat.cast_add,Nat.cast_sum]
    change _ ≤ (width r (first f):ℚ) + ∑ i, (width r (more f i):ℚ)
    change _ ≤ (width r (first f):ℚ) + c + (_ + _ * c) at b
    rw [e,add_mul,one_mul] at d
    linarith
  exact_mod_cast w

end SSEID.Hill
end
