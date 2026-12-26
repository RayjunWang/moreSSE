import Paper.LongBase
import Paper.LongLower
import Paper.MassBound

/-! # Exact minimum lag and strong length for binary matrices of orders t+3 and 3 -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}


theorem base_entries (i : V 0) (k : ℕ) :
    (base^k) i x ≤ 1 ∧ (base^k) i y ≤ k+1 ∧ (base^k) i z ≤ (k+1)^2 := by
  induction k with
  | zero =>
    rw [pow_zero]
    simp [Matrix.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    rw [pow_succ,col_x,col_y,col_z]
    obtain ⟨p,q,r⟩ := ih
    exact ⟨p,by omega,(Nat.add_le_add q r).trans (by nlinarith)⟩

theorem base_growth (k : ℕ) : mass (base^k) ≤ 9*(k+1)^2 := by
  rw [show 9*(k+1)^2 = Fintype.card (V 0) * (Fintype.card (V 0) * (k+1)^2)
      by rw [card];ring]
  apply mass_le
  intro i j
  obtain ⟨a,b,c⟩ := base_entries i k
  have d : k+1 ≤ (k+1)^2 := by nlinarith
  rcases j with j|j
  · fin_cases j
    · exact a.trans ((by omega : 1 ≤ k+1).trans d)
    · exact b.trans d
    · exact c
  exact Fin.elim0 j

theorem base_entropy : ZeroEntropy base := by
  obtain ⟨_,_,p⟩ := (steps.empty base).lag
  exact lag_entropy p base_growth

theorem exact_paths (t a h : ℕ) (ha : 0 < a) (hh : 0 < h) :
    ZeroEntropy (G t a h) ∧
    (∃ U W, Lag (G t a h) base U W (paths t a h)) ∧
    (∀ {U W d}, Lag (G t a h) base U W d → paths t a h ≤ d) ∧
    (∃ v, ValidWord ⟨_,listed (G t a h)⟩ ⟨_,listed base⟩ v ∧ v.length = paths t a h) ∧
    (∀ v, ValidWord ⟨_,listed (G t a h)⟩ ⟨_,listed base⟩ v → paths t a h ≤ v.length) := by
  have w := upper t a h ha hh
  obtain ⟨_,_,p⟩ := w.lag
  exact ⟨lag_entropy p base_growth,w.lag,lower,w.valid,
    fun _ hv => steps.lower (X:=G t a h) (Y:=base) lower hv⟩

def BinaryFull (M : Matrix (V t) (V t) ℕ) :=
  (∀ i j, M i j ≤ 1) ∧ ∀ i, (∃ j, M i j ≠ 0) ∧ ∃ j, M j i ≠ 0

theorem exponential (t : ℕ) :
    Fintype.card (V t) = t+3 ∧ Fintype.card (V 0) = 3 ∧ BinaryFull (G t 1 1) ∧
    BinaryFull base ∧ ZeroEntropy (G t 1 1) ∧ ZeroEntropy base ∧
    IsLeast {d | ∃ U W, Lag (G t 1 1) base U W d} (2^t) ∧
    IsLeast {d | ∃ z, ValidWord ⟨_,listed (G t 1 1)⟩ ⟨_,listed base⟩ z ∧ z.length = d} (2^t) := by
  have p : paths t 1 1 = 2^t := by
    rw [paths,one_mul]
    have : 0 < 2^t := by positivity
    omega
  obtain ⟨e,u,b,v,c⟩ := exact_paths t 1 1 one_pos one_pos
  rw [← p]
  refine ⟨card t,card 0,⟨binary le_rfl le_rfl,full (.inl one_pos)⟩,
    ⟨binary (Nat.zero_le _) (Nat.zero_le _),full (.inr rfl)⟩,e,base_entropy,
    ⟨u,?_⟩,⟨v,?_⟩⟩
  · rintro _ ⟨_,_,p⟩
    exact b p
  · rintro _ ⟨z,p,rfl⟩
    exact c z p

end WilliamsSSE.Paper.Words.Long
