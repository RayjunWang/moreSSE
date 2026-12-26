import SSE

/-! # A bounded reachability rank for individual coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}

def Path (A : Matrix I I ℕ) (i j : I) := ∃ n : Fin (Fintype.card I), (A^n.val) i j ≠ 0

instance pathDecidable (A : Matrix I I ℕ) (i j : I) : Decidable (Path A i j) := by
  unfold Path
  infer_instance

theorem path (h : (A^n) i j ≠ 0) : Path A i j := by
  obtain ⟨k,u,v⟩ := Williams.Components.shorten h
  exact ⟨⟨k,u⟩,v⟩

theorem Path.self (A : Matrix I I ℕ) (i : I) : Path A i i :=
  path (n:=0) (by simp)

theorem Path.edge (h : A i j ≠ 0) : Path A i j := path (n:=1) (by simpa)

theorem Path.chain (h : Path A i j) (g : Path A j k) : Path A i k := by
  obtain ⟨x,u⟩ := h
  obtain ⟨y,v⟩ := g
  exact path (Williams.Components.path_join u v)

def downstream (A : Matrix I I ℕ) (i : I) := univ.filter (Path A i)
def depth (A : Matrix I I ℕ) (i : I) := (downstream A i).card

theorem belongs : j ∈ downstream A i ↔ Path A i j := by simp [downstream]

theorem depth_positive (A : Matrix I I ℕ) (i : I) : 0 < depth A i :=
  card_pos.mpr ⟨i,belongs.mpr (Path.self _ _)⟩

theorem depth_le (A : Matrix I I ℕ) (i : I) : depth A i ≤ Fintype.card I :=
  card_le_univ _

theorem Path.lower (h : Path A i j) (t : ¬Path A j i) : depth A j < depth A i := by
  apply card_lt_card
  exact ⟨fun _ e => belongs.mpr (h.chain (belongs.mp e)),fun q =>
    t (belongs.mp (q (belongs.mpr (Path.self _ _))))⟩

theorem edge_return (h : A i j ≠ 0) (t : Path A j i) :
    ∃ p, 0 < p ∧ p ≤ Fintype.card I ∧ (A^p) i i ≠ 0 := by
  obtain ⟨n,w⟩ := t
  refine ⟨1+n.val,by omega,by omega,?_⟩
  exact Williams.Components.path_join (by simpa using (show A i j ≠ 0 from h)) w

end WilliamsSSE.Paper.Orbit
end
