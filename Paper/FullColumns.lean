import Paper.Anchored

/-! # Lifting a marked formula to the whole expanded graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Action Williams.Subdivision Williams.Rounding Williams.Rounding.Hub
open Matrix Sum PowerSeries
variable {I J K L T W Λ Ψ : Type} {a b m n r N k d l : ℕ}
variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
local notation "M" => Matrix I I ℕ
variable {F G H : ℕ → Matrix I I ℕ} {E : Matrix I I ℕ}

variable {o : I → Λ} {c : Λ}
variable {A B L R : Matrix I I S} {C : Matrix I J ℕ} {U : Matrix J J S}
theorem Anchored.cores (h : Anchored N o c (code A) (code B) C U) (p : Valid A) (q : Valid B)
    (g : Generates A C) (l : FiniteM L) (r : FiniteM R) (e : L*A=B*R)
    (act : L*constM C = constM C*U) (x : Expansion (code A)) (y : Expansion (code B)) :
    Tracked N x.graph y.graph (first I x.R) (first I y.R) L (paint o c x.R) (paint o c y.R) := by
  refine ⟨l,?_⟩
  intro m n α β
  obtain ⟨n,P,u,w,hc,v⟩ := (h.realize x y).2 α β
  refine ⟨n,P,u,w,hc,?_⟩
  apply g.ext
  · rw [Matrix.smul_mul,← constM_mul,Matrix.mul_assoc P,Matrix.mul_assoc (constM _),
      act,← Matrix.mul_assoc (constM _),← constM_mul]
    exact v
  · have a := (((core_relation p x).along w.word).shift n)
    have b := (core_relation q y).right r
    rw [Matrix.mul_zero,smul_zero,← Matrix.mul_assoc,← constM_mul,← Matrix.smul_mul] at a
    rw [Matrix.zero_mul] at b
    rw [Matrix.mul_assoc (constM _),e,← Matrix.mul_assoc (constM _)]
    exact a.trans b.symm
theorem full_tracks (x : Expansion F) (y : Expansion G)
    (h : Tracked N x.graph y.graph (first I x.R) (first I y.R) L (paint o c x.R) (paint o c y.R)) :
    Tracked N x.graph y.graph (1 : Matrix (I ⊕ x.R) (I ⊕ x.R) ℕ)
      (1 : Matrix (I ⊕ y.R) (I ⊕ y.R) ℕ) (onUnits x y L) (paint o c x.R) (paint o c y.R) := by
  refine ⟨((finite_const _).mul h.1).mul (reduce_finite x),?_⟩
  intro m n α β
  obtain ⟨n,P,u,w,hc,v⟩ := h.2 α β
  refine ⟨n,P,u,w,hc,?_⟩
  have a := ((retract x).along w.word).shift n
  rw [Matrix.mul_one,← Matrix.mul_assoc,← constM_mul,← Matrix.smul_mul] at a
  rw [Matrix.mul_one,constM_one,Matrix.one_mul]
  exact a.trans (v.right (reduce_finite x))

theorem Anchored.all (h : Anchored N o c (code A) (code B) C U) (p : Valid A) (q : Valid B)
    (g : Generates A C) (l : FiniteM L) (r : FiniteM R) (e : L*A=B*R)
    (act : L*constM C = constM C*U) (x : Expansion (code A)) (y : Expansion (code B)) :
    Tracked N x.graph y.graph (1 : Matrix (I ⊕ x.R) (I ⊕ x.R) ℕ)
      (1 : Matrix (I ⊕ y.R) (I ⊕ y.R) ℕ) (onUnits x y L) (paint o c x.R) (paint o c y.R) :=
  full_tracks x y (h.cores p q g l r e act x y)

end WilliamsSSE.Paper.Decoration
end
