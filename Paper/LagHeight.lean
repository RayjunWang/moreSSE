import Paper.LagMatching

/-! # A recurrent endpoint is bounded by powers of the original input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.PositiveDelay Williams.Components
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [LinearOrder I] [LinearOrder J] [LinearOrder K]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {U : Matrix I J ℕ} {V : Matrix J I ℕ} {X : Matrix J K ℕ} {Y : Matrix K J ℕ}
  {k q m n b t : ℕ} {p : Prop}

theorem entry (h : Lag A B U V k) (r : Recurrent B) (i j : J) :
    ∃ x y, B i j ≤ (A^(1+k)) x y := by
  obtain ⟨s,m,_,u⟩ := h.flip.mate r i
  obtain ⟨x,_,a⟩ := via_rect u
  obtain ⟨y,_,b,_⟩ := h.flip.mate r j
  refine ⟨x,y,?_⟩
  have g := sandwich a b B
  rwa [← h.flip.round 1,pow_one,← Matrix.mul_assoc]

def trimBits (n b : ℕ) := StableOrder.powerBits n b (1+n)

theorem entries (i : Fintype.card I ≤ n) (k₀ : k≤n) (v : ∀ i j, A i j≤2^b)
    (h : Lag A B U V k) (r : Recurrent B) :
    ∀ i j, B i j ≤ 2^trimBits n b := by
  intro x y
  obtain ⟨l,s,e⟩ := entry h r x y
  apply e.trans
  have g := StableOrder.power (StableOrder.scaled_input v) (1+k) l s
  rw [← ints_pow,ints_apply,abs_of_nonneg (Nat.cast_nonneg _)] at g
  refine (show (A^(1+k)) l s ≤ 2^StableOrder.powerBits (Fintype.card I) b (1+k)
    by exact_mod_cast g).trans ?_
  unfold trimBits
  gcongr
  exact one_le_two

end WilliamsSSE.Paper.ShortLag
end
