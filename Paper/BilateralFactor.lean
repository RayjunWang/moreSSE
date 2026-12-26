import Paper.BilateralEdges

/-!
# Factor each edge into two consecutive colored edges
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {I J K : Type}

abbrev PairArc (R : Matrix I J ℕ) (S : Matrix J I ℕ) :=
  {z : Arcs R × Arcs S // z.1.2.1 = z.2.1}

abbrev arcFin [Fintype I] [Fintype J] (R : Matrix I J ℕ) : Fintype (Arcs R) :=
  @Sigma.instFintype I (fun i => Σ j, Fin (R i j))
    (fun i => @Sigma.instFintype J (fun j => Fin (R i j)) (fun j => Fin.fintype (R i j)) _) _

def twoStep [Fintype I] [Fintype J] (R : Matrix I J ℕ) (S : Matrix J I ℕ) : Graph where
  V := PairArc R S
  finite := by
    letI := arcFin R
    letI := arcFin S
    exact Fintype.ofFinite (PairArc R S)
  edge x y := x.val.2.2.1 = y.val.1.1

variable [Fintype J] (R : Matrix I J ℕ) (S : Matrix J I ℕ)

def numbers (i j : I) :
    Fin ((R*S) i j) ≃ Σ k, Fin (R i k) × Fin (S k j) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    simp [Fintype.card_sigma, Matrix.mul_apply])

def parse (e : Arcs (R*S)) : PairArc R S :=
  let p := numbers R S e.1 e.2.1 e.2.2
  ⟨(⟨e.1,p.1,p.2.1⟩,⟨p.1,e.2.1,p.2.2⟩),rfl⟩

def pack (z : PairArc R S) : Arcs (R*S) := by
  obtain ⟨⟨⟨i,k,a⟩,⟨k',j,b⟩⟩,h⟩ := z
  change k = k' at h
  subst k'
  exact ⟨i,j,(numbers R S i j).symm ⟨k,a,b⟩⟩

end WilliamsSSE.Paper.Conjugacy
end
