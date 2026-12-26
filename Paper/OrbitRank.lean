import Paper.OrbitCompanion

/-! # The largest invertible leading Hankel minor detects the least order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}

theorem Recurs.dependency (p : Recurs x c) (w : k < n) :
    ∃ v : Col n, v ≠ 0 ∧ ∀ i, combo x v i = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le w
  induction m with
  | zero =>
    refine ⟨extend c (-1),?_,?_⟩
    · intro e
      have z := congrFun e (Fin.last k)
      simp [extend] at z
    intro i
    rw [snoc,← p i]
    ring
  | succ m ih =>
    obtain ⟨v,b,e⟩ := ih (by omega)
    refine ⟨extend v 0,?_,?_⟩
    · intro h
      apply b
      funext i
      have z := congrFun h i.castSucc
      simpa [extend] using z
    intro i
    rw [snoc,e,mul_zero,add_zero]

theorem Recurs.singular (p : Recurs x c) (w : k < n) : (hankel x n).det = 0 := by
  by_contra t
  have q := mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr t))
  obtain ⟨v,b,e⟩ := p.dependency w
  apply b
  apply q
  rw [mulVec_zero]
  funext i
  exact e i.val

open Classical in
def scan (x : Seq) (d : ℕ) :=
  ((range (d+1)).filter (fun k => (hankel x k).det ≠ 0)).sup id

theorem Least.scan_eq (p : Least x c) (w : k ≤ d) : scan x d = k := by
  classical
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact le_of_not_gt (fun a => (mem_filter.mp hi).2 (p.recurrence.singular a))
  exact Finset.le_sup (f:=id) (b:=k) (mem_filter.mpr ⟨mem_range.mpr (by omega),p.det⟩)

def fit (x : Seq) (k : ℕ) := coordinates x (slice x k k)

theorem Least.fit_eq (p : Least x c) : fit x k = c := by
  have t : slice x k k = hankel x k *ᵥ c := by
    funext i
    rw [slice,hankel_vec,add_comm k,p.recurrence]
  rw [fit,t,coordinates,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.det),one_mulVec]

theorem Kills.read (p : Kills l x) :
    Least x (fit x (scan x l.length)) ∧ scan x l.length ≤ l.length := by
  obtain ⟨k,w,c,q⟩ := p.least
  rw [q.scan_eq w,q.fit_eq]
  exact ⟨q,w⟩

end WilliamsSSE.Paper.Orbit
end
