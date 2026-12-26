import Paper.AlignedRoutes

/-! # Realization on marked columns in a finite graph with internal vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ

/-- Both directions carry a positive word. The right multiplier records
the action after transposing the graph. The colors are read at marks. -/
def Carried (k : ℕ) (o : I → Λ) (c : Λ) (F G : ℕ → B) (U V : Matrix I I S) :=
  Both k (paint o c J) c F G (first I J) U ∧
  Both k (paint o c J) c (Subdivision.flip F) (Subdivision.flip G) (first I J) Vᵀ

theorem Carried.id (h : FiniteList F) : Carried k o c F F 1 1 := by
  refine ⟨.one (.id h _),?_⟩
  rw [transpose_one]
  apply Both.one
  apply Anchored.id
  obtain ⟨m,hm⟩ := h
  exact ⟨m,fun n hn => by rw [Subdivision.flip,hm n hn,transpose_zero]⟩

theorem Carried.join (h : Carried k o c F G U V) (g : Carried k o c G H W Z) :
    Carried k o c F H (W*U) (V*Z) := by
  refine ⟨h.1.join g.1,?_⟩
  rw [transpose_mul]
  exact h.2.join g.2

theorem Carried.then_same (h : Carried k o c F G U V) (g : Carried k o c G H 1 1) :
    Carried k o c F H U V := by simpa only [Matrix.one_mul,Matrix.mul_one] using h.join g

theorem Carried.before (h : Carried k o c F G 1 1) (g : Carried k o c G H U V) :
    Carried k o c F H U V := by simpa only [Matrix.one_mul,Matrix.mul_one] using h.join g

theorem Carried.back (h : Carried k o c F G U V) (l : W*U = 1) (r : V*Z = 1) :
    Carried k o c G F W Z := by
  refine ⟨h.1.back l,h.2.back ?_⟩
  rw [← transpose_mul,r,transpose_one]

theorem Carried.rev (h : Carried k o c F G 1 1) :
    Carried k o c G F 1 1 := h.back (Matrix.one_mul _) (Matrix.one_mul _)

theorem Carried.dual (h : Carried k o c F G U V) :
    Carried k o c (Subdivision.flip F) (Subdivision.flip G) Vᵀ Uᵀ :=
  ⟨h.2,h.1⟩

theorem Carried.tracks (h : Carried k o c F G U V) (x : Expansion F) (y : Expansion G) :
    Tracks x.graph y.graph (first _ _ * first I J) (first _ _ * first I J) U :=
  (h.1.1.realize x y).forget

end WilliamsSSE.Paper.Cuts
end
