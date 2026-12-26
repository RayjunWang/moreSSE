import Paper.OutCost
import Paper.HashMass

/-! # Explicit bounds for binary linear forms and function calls -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}

variable {u v : X → Vec n}

def formCost (n c d : ℕ) := n*((c+d+1)+1)

theorem Bus.inner (hu : Bus S c u) (hv : Bus S d v) :
    Signal S (formCost n c d) (fun x => Hill.inner (u x) (v x)) := by
  have p := Signal.total (fun i x => u x i * v x i)
    (fun i => Signal.apply₂ (· * ·) (hu i) (hv i)) univ
  rw [card_univ,Fintype.card_fin] at p
  exact p

theorem Bus.toe {D : X → Mask n k} (h : Bus S c D) (p : Bus S d u) :
    Bus S (formCost n c d) (fun x => Binding.toe (k:=k) (D x) (u x)) := by
  intro i
  have b : Bus S c (fun x => fun j : Fin n => D x (tap i j)) := fun j => h _
  exact b.inner p

theorem Bus.call {f : Vec n → Vec m} (h : Bus S c u)
    (hf : Builds (coord n) (read f (coord m)) d) :
    Bus S (n*c+d) (fun x => f (u x)) := by
  have q := h.bundle.seq (hf.pull u)
  rw [read_comp] at q
  intro i
  exact q.out (Set.singleton_subset_iff.mpr ⟨_,⟨i,rfl⟩,rfl⟩)

theorem Out.call {F : X → Y} {v : Y → Bool} {Q : Code Y}
    {e : Y ≃ Vec n} (l : Layout Q e) (p : Out S c Q F)
    (h : Builds Q (single v) d) :
    Builds S (single (fun x => v (F x))) (n*c+d) := by
  have q := (p.bundle l).seq (h.pull F)
  rw [read_single] at q
  exact q

theorem Bus.alter {u : J → Vec n} (i : J) [DecidableEq J] (p : Bus S c v) :
    Out S c (tab J (coord n)) (fun x => Function.update u i (v x)) := by
  apply Out.parallel
  intro j
  by_cases h : j = i
  · subst j; simp only [Function.update_self]; exact p.out
  simp only [Function.update_of_ne h]
  exact (Bus.fixed _ _).out

end SSEID.Hill
end
