import Paper.ShortSplice
import Paper.ShortMotionPivot

/-!
# Adding acyclic source rows to a numbered graph
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay
variable {M : Type} [AddCommGroup M] [Module Z M] {a : Fin m → M} {b : Fin n → M}
variable {h : Fin n → ℕ} {s : ℕ}

def cut (B : Mat n n) (h : Fin n → ℕ) (s : ℕ) : Mat n n :=
  Matrix.of fun i j => if h i ≤ s then B i j else 0

def Lower (B : Mat n n) (h : Fin n → ℕ) : Prop :=
  ∀ i j, 0 < B i j → 0 < h j → h j < h i

def Vanish (b : Fin n → M) (h : Fin n → ℕ) : Prop :=
  ∀ i, 0 < h i → b i = 0

theorem cut_lt (i j : Fin n) (u : ℕ) :
    u < cut B h s i j ↔ h i ≤ s ∧ u < B i j := by
  simp only [cut,Matrix.of_apply]
  split <;> simp_all

theorem cut_rows (B : Mat n n) (h : Fin n → ℕ) (s : ℕ) :
    Rows id (fun i => h i ≤ s) (cut B h (s+1)) (cut B h s) (fun _ _ u => u) where
  land i j u k e := cut_lt _ _ _ |>.mpr ⟨k,((cut_lt _ _ _).mp e).2⟩
  once _ _ _ _ _ _ _ _ _ e p := ⟨e,p⟩
  reach x j u w := by
    obtain ⟨k,e⟩ := (cut_lt _ _ _).mp w
    exact ⟨x,u,k,rfl,(cut_lt _ _ _).mpr ⟨by omega,e⟩,rfl⟩

theorem Lower.copies (q : Lower B h) (s : ℕ) :
    Copies id (fun i => h i ≤ s) (cut B h (s+1)) (cut B h (s+1)) := by
  intro i j u
  refine ⟨fun e => ⟨?_,e⟩,fun e => e.2⟩
  obtain ⟨k,p⟩ := (cut_lt _ _ _).mp e
  by_contra! w
  have := q i j (Nat.zero_lt_of_lt p) (by omega)
  omega

end WilliamsSSE.Paper.ShortEdges
end
