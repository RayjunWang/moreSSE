import Paper.Subdivided

/-! # Periodic observations survive gluing at a change of subdivision -/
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
/-- Realization on a fixed choice of columns, allowing any nilpotent
unit expansions of the two weighted graphs. -/
def Anchored (N : ℕ) (o : I → Λ) (c : Λ) (F G : ℕ → M) (C : Matrix I J ℕ) (U : Matrix J J S) : Prop :=
  ∃ x : Expansion F, ∃ y : Expansion G,
    Tracked N x.graph y.graph (first I x.R*C) (first I y.R*C) U (paint o c x.R) (paint o c y.R)

variable {C : Matrix I J ℕ} {U V : Matrix J J S}

theorem Anchored.realize (h : Anchored N o c F G C U) (x : Expansion F) (y : Expansion G) :
    Tracked N x.graph y.graph (first I x.R*C) (first I y.R*C) U (paint o c x.R) (paint o c y.R) := by
  obtain ⟨z,t,h⟩ := h
  have p := Tracked.join ((match_expansions N o c x z).inner C) h
  simpa only [Matrix.one_mul,Matrix.mul_one] using p.join ((match_expansions N o c t y).inner C)

theorem Anchored.id (h : FiniteList F) (C : Matrix I J ℕ) : Anchored N o c F F C 1 := by
  obtain ⟨x⟩ := expand h
  exact ⟨x,x,Preserved.skip _ _ _ _⟩

theorem Anchored.join (h : Anchored N o c F G C U) (g : Anchored N o c G H C V) : Anchored N o c F H C (V*U) := by
  obtain ⟨x,y,h⟩ := h
  obtain ⟨z,t,g⟩ := g
  refine ⟨x,t,?_⟩
  have p := h.join ((match_expansions N o c y z).inner C)
  simpa only [Matrix.one_mul] using p.join g

theorem Anchored.rev (h : Anchored N o c F G C U) (p : FiniteM V) (e : U*V=1) : Anchored N o c G F C V := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨y,x,h.back p e⟩

omit [DecidableEq J] [DecidableEq K] in
theorem Anchored.select (h : Anchored N o c F G C U) (R : Matrix J K ℕ) (Z : Matrix K K S)
    (p : FiniteM Z) (e : U*constM R=constM R*Z) : Anchored N o c F G (C*R) Z := by
  obtain ⟨x,y,h⟩ := h
  refine ⟨x,y,?_⟩
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact h.restrict _ _ _ p e

theorem Anchored.full {M₀ : Matrix I I S} (x : Expansion F) (y : Expansion G)
    (h : Tracked N x.graph y.graph (first I x.R) (first I y.R) M₀ (paint o c x.R) (paint o c y.R)) :
    Anchored N o c F G 1 M₀ := by
  refine ⟨x,y,?_⟩
  rwa [Matrix.mul_one,Matrix.mul_one]

/-- Keep an inverse as well. This permits a change of orientation
even when the inverse was supplied as a formal series. -/
def Both (N : ℕ) (o : I → Λ) (c : Λ) (F G : ℕ → M) (C : Matrix I J ℕ) (U : Matrix J J S) :=
  Anchored N o c F G C U ∧ ∃ V : Matrix J J S, U*V=1 ∧ V*U=1 ∧ Anchored N o c G F C V

section Reverse
variable {C : Matrix I J ℕ} {U V : Matrix J J S}

theorem Both.make (h : Anchored N o c F G C U) (p : FiniteM V) (e : U*V=1) (g : V*U=1) :
    Both N o c F G C U := ⟨h,V,e,g,h.rev p e⟩

theorem Both.one (h : Anchored N o c F G C 1) : Both N o c F G C 1 :=
  .make h FiniteM.one (Matrix.one_mul _) (Matrix.one_mul _)

theorem Both.join (h : Both N o c F G C U) (g : Both N o c G H C V) :
    Both N o c F H C (V*U) := by
  obtain ⟨h,T,a,b,x⟩ := h
  obtain ⟨g,R,c,d,y⟩ := g
  refine ⟨h.join g,T*R,?_,?_,y.join x⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc U,a,Matrix.one_mul,c]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc R,d,Matrix.one_mul,b]

theorem Both.back (h : Both N o c F G C U) (e : V*U=1) : Both N o c G F C V := by
  obtain ⟨g,W,a,b,p⟩ := h
  have d : V=W := by rw [← Matrix.mul_one V,← a,← Matrix.mul_assoc,e,Matrix.one_mul]
  rw [d]
  exact ⟨p,U,b,a,g⟩

theorem Both.shear {i j : J} (ne : i ≠ j) (l : ℕ)
    (h : Anchored N o c F G C (transvection i j ((X : S)^l))) :
    Both N o c F G C (transvection i j ((X : S)^l)) := by
  apply Both.make (V := transvection i j (-((X : S)^l))) h
  · intro u v
    rw [transvection,Matrix.add_apply,Matrix.single_apply]
    apply (FiniteM.one _ _).add
    split
    · exact (IP.pow l).neg
    · exact IP.zero
  · rw [transvection_mul_transvection_same _ _ ne,add_neg_cancel,transvection_zero]
  · rw [transvection_mul_transvection_same _ _ ne,neg_add_cancel,transvection_zero]

end Reverse


end WilliamsSSE.Paper.Decoration
end
