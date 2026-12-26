import Paper.UpperFlags

/-! # Evaluating matrix expressions on a submodule and its quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type}    
    {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}
variable {r : (I ⊕ J) ≃ K} {W : Matrix K K R}
  {P : Matrix I I Z} {Q : Matrix J J Z} {F : Matrix K K Z} {N : ℕ}
variable {A' : Matrix I I R} {B' : Matrix J J R} {W' : Matrix K K R}

namespace Flags
theorem entry : Flags r W A B ↔
    (∀ i j, W (r (.inl i)) (r (.inl j)) = A i j) ∧
    (∀ i j, W (r (.inr i)) (r (.inr j)) = B i j) ∧
    (∀ i j, W (r (.inr i)) (r (.inl j)) = 0) := by
  constructor
  · rintro ⟨C,e⟩
    exact ⟨fun i j => congrFun (congrFun e (.inl i)) (.inl j),
      fun i j => congrFun (congrFun e (.inr i)) (.inr j),
      fun i j => congrFun (congrFun e (.inr i)) (.inl j)⟩
  rintro ⟨a,b,c⟩
  refine ⟨Matrix.of fun i j => W (r (.inl i)) (r (.inr j)),?_⟩
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [a,b,c]

theorem zero (r : I ⊕ J ≃ K) : Flags r (0 : Matrix K K R) 0 0 :=
  entry.mpr ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem add (a : Flags r W A B) (b : Flags r W' A' B') : Flags r (W+W') (A+A') (B+B') := by
  obtain ⟨x,y,z⟩ := entry.mp a
  obtain ⟨l,m,n⟩ := entry.mp b
  rw [entry]
  exact ⟨fun i j => by simp [x,l], fun i j => by simp [y,m], fun i j => by simp [z,n]⟩

theorem neg (a : Flags r W A B) : Flags r (-W) (-A) (-B) := by
  obtain ⟨x,y,z⟩ := entry.mp a
  exact entry.mpr ⟨fun i j => by simp [x],fun i j => by simp [y],fun i j => by simp [z]⟩

theorem sub (a : Flags r W A B) (b : Flags r W' A' B') : Flags r (W-W') (A-A') (B-B') := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem smul (a : Flags r W A B) (x : R) : Flags r (x • W) (x • A) (x • B) := by
  obtain ⟨h,j,k⟩ := entry.mp a
  exact entry.mpr ⟨fun i l => by simp [h],fun i l => by simp [j],fun i l => by simp [k]⟩

theorem sum {X : Type} {w : X → Matrix K K R} {a : X → Matrix I I R} {b : X → Matrix J J R}
    (s : Finset X) (h : ∀ i, Flags r (w i) (a i) (b i)) :
    Flags r (∑ i ∈ s, w i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact zero _
  | insert i s t ih => simp only [sum_insert t];exact (h i).add ih

theorem mul [Fintype I] [Fintype J] [Fintype K] (a : Flags r W A B) (b : Flags r W' A' B') :
    Flags r (W*W') (A*A') (B*B') := by
  obtain ⟨C,e⟩ := a
  obtain ⟨D,f⟩ := b
  refine ⟨A*D+C*B',?_⟩
  rw [← submatrix_mul_equiv W W' r r r,e,f,fromBlocks_multiply]
  simp

theorem one [DecidableEq I] [DecidableEq J] [DecidableEq K] (r : I ⊕ J ≃ K) :
    Flags r (1 : Matrix K K R) 1 1 := by
  apply entry.mpr
  simp [Matrix.one_apply,r.injective.eq_iff]

theorem pow [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (a : Flags r W A B) (m : ℕ) : Flags r (W^m) (A^m) (B^m) := by
  induction m with
  | zero => simp only [pow_zero];exact one _
  | succ m ih => simp only [pow_succ];exact ih.mul a

end Flags

end WilliamsSSE.Paper.Upper
end
