import Paper.SpectralAction

/-! # An identity summand and its zero marking -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M T : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  {k c p n m N l : ℕ} {P Q L D : Matrix I I Z} {e : I ↪ ℕ}
  {a b : I → M} {u v : I → T}

def pad (P : Matrix I I Z) := fromBlocks P 0 0 (1:Matrix I I Z)
def ext (b : I → M) : I ⊕ I → M := Sum.elim b 0

omit [DecidableEq I] in
theorem ext_eval (b : I → M) (v : I ⊕ I → Z) :
    Marks.ev (ext b) v = Marks.ev b (v ∘ Sum.inl) := by
  simp [Marks.ev,ext,Fintype.sum_sum_type]

theorem padded (x : Model P b) : Model (pad P) (ext b) := by
  constructor
  · intro m
    obtain ⟨v,rfl⟩ := x.spans m
    exact ⟨Sum.elim v 0,(ext_eval b _).trans rfl⟩
  intro v
  rw [ext_eval,x.exactness]
  constructor
  · rintro ⟨y,t⟩
    refine ⟨Sum.elim y (v ∘ Sum.inr),?_⟩
    rw [pad,fromBlocks_mulVec]
    funext i
    rcases i with i|i <;> simp [Function.comp_def]
    exact congrFun t i
  rintro ⟨y,rfl⟩
  refine ⟨y ∘ Sum.inl,?_⟩
  rw [pad,fromBlocks_mulVec,zero_mulVec,add_zero]
  rfl

theorem padded_based (x : Elementary.layer P 0=1) : Elementary.layer (pad P) 0=1 := by
  change Elementary.aug.mapMatrix (Joint.diagBlock P (1:Matrix I I Z))=1
  change Elementary.aug.mapMatrix P = 1 at x
  rw [Joint.map,x,map_one,Joint.diagBlock,fromBlocks_one]

theorem padded_subst (P : Matrix I I Z) (c : ℕ) :
    (substY c).mapMatrix (pad P) = pad ((substY c).mapMatrix P) := by
  change (substY c).mapMatrix (Joint.diagBlock P (1:Matrix I I Z))=_
  rw [Joint.map,map_one]
  rfl

omit [DecidableEq I] in
theorem ext_action {F : M →ₗ[Z] M} {E T : Matrix I I Z}
    (x : Model P b) (s : Marks.cols b L = F ∘ b) :
    Marks.cols (ext b) (fromBlocks L P E T) = F ∘ ext b := by
  funext i
  rcases i with i|i
  · rw [Marks.cols,ext_eval]
    exact congrFun s i
  rw [Marks.cols,ext_eval]
  change Marks.cols b P i = F 0
  rw [x.kills,map_zero]
  rfl

end WilliamsSSE.Paper.Spectral
end
