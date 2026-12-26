import Paper.ImageRestriction

/-! # Signed paths with an exact length, dimension and bit bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}
variable {F : Z m m} {G : Z n n} {X : Z m n} {i j : ℕ}

inductive Path (d b : ℕ) : ∀ {m n : ℕ}, Z m m → Z n n → Z m n → ℕ → Prop where
  | empty {m : ℕ} (F : Z m m) : m ≤ d → Path d b F F 1 0
  | single {m n : ℕ} (R : Z m n) (S : Z n m) :
      m ≤ d → n ≤ d → Small b R → Small b S → Path d b (R*S) (S*R) R 1
  | join {m n k i j : ℕ} {F : Z m m} {G : Z n n} {T : Z k k} {X : Z m n} {Y : Z n k} :
      Path d b F G X i → Path d b G T Y j → Path d b F T (X*Y) (i+j)

theorem Path.step {S : Z n m} (f : F=X*S) (g : G=S*X)
    (u : m ≤ d) (v : n ≤ d) (x : Small b X) (y : Small b S) : Path d b F G X 1 :=
  f.symm ▸ g.symm ▸ Path.single X S u v x y

theorem Path.weaken (w : Path d b F G X l) (u : d ≤ k) (v : b ≤ t) :
    Path k t F G X l := by
  induction w with
  | empty T h => exact .empty _ (h.trans u)
  | single R S i j x y => exact .single _ _ (i.trans u) (j.trans u) (x.weaken v) (y.weaken v)
  | join _ _ p q => exact p.join q

theorem Path.dual (w : Path d b F G X l) : Path d b Gᵀ Fᵀ Xᵀ l := by
  induction w with
  | empty T h => rw [Matrix.transpose_one]; exact .empty _ h
  | single R S i j x y =>
    exact .step (S:=Sᵀ) (transpose_mul ..) (transpose_mul ..) j i (fun a b => x b a) (fun a b => y b a)
  | @join _ _ _ i j _ _ _ _ _ _ _ p q =>
    rw [transpose_mul,Nat.add_comm i j]
    exact q.join p

open Williams.StationaryTriangles WilliamsSSE.Signed

theorem Path.evaluate {H : Type} [AddCommGroup H] (w : Path d b F G X l)
    (s : MatrixRule H) : ∃ z, Chain s F G X z := by
  induction w with
  | empty T h => exact ⟨_,.nil _⟩
  | single R S _ _ _ _ => exact ⟨_,Chain.step (Q:=S) rfl rfl⟩
  | join _ _ p q =>
    obtain ⟨_,x⟩ := p
    obtain ⟨_,y⟩ := q
    exact ⟨_,x.join y⟩

end WilliamsSSE.Paper.ImageBasis
end
