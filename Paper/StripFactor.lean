import Paper.StripPatch

/-! # A simultaneous rectangular factorization -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Layered
variable {D : Diagram I A B k} (f : Layered D) {c : ℕ}


abbrev Outside (d : ℕ) := {i : I // ¬ f.group d i}
abbrev Space (d : ℕ) (T : Type) := f.Outside d ⊕ T

namespace Patch
variable {T : Type} [Fintype T] {f : Layered D} (p : f.Patch d c T)

def old (j : f.Space d T) := Sum.elim (fun u => u.val) (fun t => (p.index t).val) j

def carry : Rect (f.Space d T) I :=
  of fun j i => Sum.elim (fun u => if u.val = i then 1 else 0) (fun t => p.coeff t i) j

def lane (X : Rect I I) (Z : Rect I T) : Rect I (f.Space d T) :=
  of fun i j => Sum.elim (fun u => X i u.val) (Z i) j

theorem factor (X : Rect I I) (Z : Rect I T)
    (h : ∀ i j, f.group d j → (Z*p.coeff) i j = X i j) :
    lane (d:=d) (f:=f) X Z * p.carry = X := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [lane,carry,of_apply,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_one,mul_zero]
  by_cases q : f.group d j
  · have a (u : f.Outside d) : u.val ≠ j := fun s => u.property (s.symm ▸ q)
    simp only [a,if_false,sum_const_zero,zero_add]
    exact h i j q
  · let x : f.Outside d := ⟨j,q⟩
    have a (u : f.Outside d) : u.val = j ↔ u = x := ⟨fun s => Subtype.ext s,fun s => by subst u;rfl⟩
    have b (t : T) : p.coeff t j = 0 :=
      Nat.eq_zero_of_not_pos fun g => q (p.matched g).1
    simp [a,b,x]

def upCol := lane (d:=d) (f:=f) D.R p.top
def downCol := lane (d:=d) (f:=f) D.S p.bot
def upNew := p.carry * p.upCol
def downNew := p.carry * p.downCol

theorem facR : p.upCol * p.carry = D.R :=
  p.factor D.R p.top fun i j q => (p.restores i j q).1

theorem facS : p.downCol * p.carry = D.S :=
  p.factor D.S p.bot fun i j q => (p.restores i j q).2

theorem equal_data {j : f.Space d T} {i : I} (h : 0 < p.carry j i) :
    f.tag i = f.tag (p.old j) ∧ D.level i = D.level (p.old j) ∧
    f.height i = f.height (p.old j) := by
  cases j with
  | inl u =>
    have a : u.val = i := by by_contra e; simp [carry,e] at h
    subst i
    exact ⟨rfl,rfl,rfl⟩
  | inr t =>
    have r := p.matched (t:=t) (i:=i) h
    have e : f.tag i = f.tag (p.index t).val := congrArg Prod.fst r.2
    have z : D.level i = D.level (p.index t).val :=
      congrArg (fun s : Tag × Fin (k+1) => s.2.val) r.2
    exact ⟨e,z,r.1.2.trans (p.index t).property.2.symm⟩

theorem top_pos {i : I} {j : f.Space d T} (h : 0 < p.upCol i j) :
    0 < D.R i (p.old j) := by
  cases j with
  | inl u => exact h
  | inr t => exact p.front h

theorem bot_pos {i : I} {j : f.Space d T} (h : 0 < p.downCol i j) :
    0 < D.S i (p.old j) := by
  cases j with
  | inl u => exact h
  | inr t => exact p.rear h

end Patch

end Layered

end WilliamsSSE.Paper.Strip
end
