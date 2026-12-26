import Paper.TimeColumnBasis

/-! # Numbered frames for the successive image layers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset Williams.PositiveDelay
open ImageBasis (Layer)
namespace Stair
variable {m₀ n₀ k l N d r i : ℕ} {F : Pivot.Z m₀ m₀} {G : Pivot.Z n₀ n₀}
  {U : Pivot.Z m₀ n₀} {C : Pivot.Z m₀ k} {D : Pivot.Z m₀ r}

section
variable {r m n : ℕ} (L : Matrix (Fin r) (Fin m) ℤ) (R : Matrix (Fin r) (Fin n) ℤ)

def joinCols : Matrix (Fin r) (Fin (m+n)) ℤ :=
  Matrix.of fun i j => Sum.elim (L i) (R i) (finSumFinEquiv.symm j)

theorem join_left (i : Fin r) (j : Fin m) :
    joinCols L R i (Fin.castAdd n j)=L i j := by simp [joinCols]

theorem join_right (i : Fin r) (j : Fin n) :
    joinCols L R i (Fin.natAdd m j)=R i j := by simp [joinCols]

end

theorem generated_join (U : Pivot.Z m₀ n₀) (F : Pivot.Z m₀ m₀) (i : ℕ)
    (v : Fin m₀ → ℤ) :
    Minors.generated (ImageBasis.mix F U i) v ↔ Minors.generated (joinCols U (F^i)) v := by
  change Minors.generated (ImageBasis.mix F U i) v ↔
    Minors.generated ((ImageBasis.mix F U i).submatrix id finSumFinEquiv.symm) v
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x ∘ finSumFinEquiv.symm,?_⟩
    rw [submatrix_mulVec_equiv]
    simp [Function.comp_def]
  rintro ⟨x,rfl⟩
  rw [submatrix_mulVec_equiv]
  exact ⟨_,rfl⟩

structure Frame (m : ℕ) where
  rank : ℕ
  mat : Pivot.Z m rank

def Frame.id (m : ℕ) : Frame m := ⟨m,1⟩

def middle (F : Pivot.Z m₀ m₀) (U : Pivot.Z m₀ n₀) (i : ℕ) : Frame m₀ :=
  let A := joinCols U (F^i)
  ⟨(Pivot.select A).k,ColumnBasis.basis A⟩

theorem middle_ok (F : Pivot.Z m₀ m₀) (U : Pivot.Z m₀ n₀) (i : ℕ) :
    Layer F U i (middle F U i).mat := by
  have t := ColumnBasis.basis_correct (joinCols U (F^i))
  apply ImageBasis.layer
  exact ⟨t.independent,fun v => (generated_join U F i v).trans (t.covers v)⟩

def between (F : Pivot.Z m₀ m₀) (U : Pivot.Z m₀ n₀) (l : ℕ) (C : Frame m₀) (i : ℕ) :=
  if i=0 then Frame.id m₀ else if i=l then C else middle F U i

theorem between_ok {T : Frame m₀} (w : Layer F U l T.mat) (i : ℕ) :
    Layer F U i (between F U l T i).mat := by
  unfold between
  by_cases e : i=0
  · rw [if_pos e,e]
    exact ImageBasis.start _ _
  rw [if_neg e]
  by_cases a : i=l
  · rw [if_pos a,a]
    exact w
  rw [if_neg a]
  exact middle_ok _ _ _

end Stair

end WilliamsSSE.Paper.Fast
end
