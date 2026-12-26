import Paper.ExactStairs
import SSE

/-!
# Signed comparison by adjacent lattice bases

The word length is the specified positive lag. Each rectangle uses
only two consecutive bases, including the prescribed endpoint bases.
The signed group element computed along this word is canonical.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stairs
open Matrix Minors Williams.StationaryTriangles
open WilliamsSSE.Signed (Chain)

variable {r i l : ℕ} {T U B R : M r}
  {G : Type} [AddCommGroup G] {s : MatrixRule G}

def forward (C : ℕ → M r) (i : ℕ) := divide (C i) (C (i+1))
def reverse (T : M r) (C : ℕ → M r) (i : ℕ) := divide (C (i+1)) (T*C i)

def bill (s : MatrixRule G) (T : M r) (C : ℕ → M r) (l : ℕ) :=
  ∑ i ∈ Finset.range l, s.cost (forward C i) (reverse T C i)

theorem word (e : T*U=U*B) (C : ℕ → M r) (x : C 0=1)
    (h : ∀ i, frame T U i (C i)) (s : MatrixRule G) (k : ℕ) :
    Chain s T (action T (C k)) (C k) (bill s T C k) := by
  induction k with
  | zero =>
    have d := action_mul e (h 0)
    rw [x,Matrix.one_mul,Matrix.mul_one] at d
    rw [x,d,bill,Finset.range_zero,Finset.sum_empty]
    exact .nil _
  | succ k ih =>
    obtain ⟨a,b⟩ := factorization e (h k) (h (k+1))
    have v := ih.join (Chain.step a b)
    rw [(coordinates (h k) (h (k+1))).1] at v
    rw [bill,Finset.sum_range_succ]
    exact v

theorem signed (u : T.det ≠ 0) (e : T*U=U*B) (v : U*R=T^l) (p : 0 < l) :
    ∃ c : ∀ i j, Recipe (enlarged T U i) (gcds (enlarged T U i)) j,
      let C := chain c l
      (∀ i j, (c i j).count ≤ Nat.clog 2 T.det.natAbs + 1) ∧
      (∀ i, C i * forward C i = C (i+1) ∧ C (i+1) * reverse T C i = T*C i) ∧
      (∀ i, action T (C i) = forward C i * reverse T C i ∧
        action T (C (i+1)) = reverse T C i * forward C i) ∧
      (∀ i x y, (C i).det ∣ ((C i).adjugate * C (i+1)) x y ∧
        (C (i+1)).det ∣ ((C (i+1)).adjugate * (T*C i)) x y) ∧
      ∀ s : MatrixRule G, Chain s T B U (bill s T C l) := by
  obtain ⟨c,q,x,z,h⟩ := staircases u v p
  refine ⟨c,q,fun i => ⟨(coordinates (h i) (h _)).1,(transition e (h i) (h _)).1⟩,
    fun i => factorization e (h i) (h _),fun i a b =>
      ⟨(coordinates (h i) (h _)).2 a b,(transition e (h i) (h _)).2 a b⟩,?_⟩
  intro s
  have w := word e _ x h s l
  have y := h l
  rw [z] at w y
  have a : action T U = B := by unfold action; rw [e,divide_mul y.1]
  rwa [a] at w

theorem canonical (u : T.det ≠ 0) (e : T*U=U*B) (v : U*R=T^l) (p : 0 < l)
    {a : G} (w : Chain s T B U a) :
    ∃ c : ∀ i j, Recipe (enlarged T U i) (gcds (enlarged T U i)) j,
      (∀ i j, (c i j).count ≤ Nat.clog 2 T.det.natAbs + 1) ∧
      bill s T (chain c l) l = a := by
  obtain ⟨c,g,_,_,_,h⟩ := signed (G:=G) u e v p
  exact ⟨c,g,WilliamsSSE.Signed.unique (h s) w⟩

end WilliamsSSE.Paper.Stairs
end
