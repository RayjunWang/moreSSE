import Paper.Tables

/-!
# Bit-level semantics of serialization

A layout equates a set of readable wires with the physical coordinates
of the serialized string, up to free constant wires. A layout thus works
in both directions, regardless of the order of its blocks.
-/

set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Binding Codec Enrollment Rates
open scoped Classical
variable {X Y : Type} {a b : ℕ}

def bit (x : ZMod 2) : Bool := decide (x.val = 1)
def coord (k : ℕ) : Code (Vec k) := Set.range fun i : Fin k => fun x => bit (x i)
def raw (w : ℕ → ℕ) : Ports (fun n => Vec (w n)) := fun n => coord (w n)
def tab (J : Type) (S : Code X) : Code (J → X) := ⋃ j, read (fun f => f j) S

def Layout (S : Code X) (e : X ≃ Vec a) : Prop :=
  (∀ i, (fun x => bit (e x i)) ∈ S) ∧
  ∀ w ∈ S, w ∈ constants X ∨ ∃ i, w = fun x => bit (e x i)

theorem narrow_raw {w : ℕ → ℕ} (hw : Poly w) : Narrow (raw w) :=
  ⟨_,poly_fin hw,fun _ => range_width _⟩

namespace Layout
variable {S : Code X} {T : Code Y} {e : X ≃ Vec a} {q : Y ≃ Vec b}

theorem refl (k : ℕ) : Layout (coord k) (Equiv.refl _) := by
  refine ⟨fun i => ⟨i,rfl⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact .inr ⟨i,rfl⟩

theorem cast (h : Layout S e) (hab : a = b) : Layout S (castWidth e hab) := by
  subst b
  exact h

theorem prod (h : Layout S e) (k : Layout T q) : Layout (duo S T) (join e q) := by
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    simp only [join,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,
      Equiv.symm_apply_apply]
    cases j with
    | inl j => exact .inl ⟨_,h.1 j,rfl⟩
    | inr j => exact .inr ⟨_,k.1 j,rfl⟩
  · rintro _ (⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩)
    · rcases h.2 w hw with ⟨c,rfl⟩|⟨i,rfl⟩
      · exact .inl ⟨c,rfl⟩
      · refine .inr ⟨finSumFinEquiv (.inl i),?_⟩
        funext x
        simp only [join,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,
          Equiv.symm_apply_apply]
        rfl
    · rcases k.2 w hw with ⟨c,rfl⟩|⟨i,rfl⟩
      · exact .inl ⟨c,rfl⟩
      · refine .inr ⟨finSumFinEquiv (.inr i),?_⟩
        funext x
        simp only [join,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,
          Equiv.symm_apply_apply]
        rfl

theorem vector {J : Type} (idx : J ≃ Fin b) (h : Layout S e) :
    Layout (tab J S) (block idx e) := by
  constructor
  · intro i
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp only [block,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,
      Equiv.symm_apply_apply]
    exact Set.mem_iUnion.mpr ⟨idx.symm j,_,h.1 k,rfl⟩
  · intro w hw
    obtain ⟨j,u,hu,rfl⟩ := Set.mem_iUnion.mp hw
    rcases h.2 u hu with ⟨c,rfl⟩|⟨i,rfl⟩
    · exact .inl ⟨c,rfl⟩
    · refine .inr ⟨finProdFinEquiv (idx j,i),?_⟩
      funext x
      simp only [block,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,
        Equiv.symm_apply_apply,Equiv.curry_symm_apply,Function.uncurry,Equiv.refl_apply]

theorem forward (h : Layout S e) : read e (coord a) ⊆ S := by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact h.1 i

theorem reverse (h : Layout S e) : read e.symm S ⊆ coord a ∪ constants (Vec a) := by
  rintro _ ⟨w,hw,rfl⟩
  rcases h.2 w hw with ⟨b,rfl⟩ | ⟨i,rfl⟩
  · exact .inr ⟨b,rfl⟩
  · exact .inl ⟨i,funext fun y => by simp⟩

end Layout

variable {A B : ℕ → Type} {w : ℕ → ℕ} {S : Ports A} {Q : Ports B}

theorem Gets.serialize {e : ∀ n, B n ≃ Vec (w n)}
    (h : ∀ n, Layout (Q n) (e n)) {f : ∀ n, A n → B n} (hf : Gets S Q f) :
    Gets S (raw w) (fun n x => e n (f n x)) :=
  (Gets.by_wire (S:=Q) (Q:=raw w) (f:=fun n => (e n).toFun)
    (fun n => (h n).forward)).comp hf

theorem Gets.deserialize {e : ∀ n, B n ≃ Vec (w n)}
    (h : ∀ n, Layout (Q n) (e n)) {f : ∀ n, A n → Vec (w n)} (hf : Gets S (raw w) f) :
    Gets S Q (fun n x => (e n).symm (f n x)) := by
  have k : Gets (raw w) Q (fun n => (e n).symm.toFun) :=
    ⟨_,poly_const 0,fun n => ⟨_,_,.start,le_rfl,(h n).reverse⟩⟩
  exact k.comp hf

end SSEID.Circuit
end
