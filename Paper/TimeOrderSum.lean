import Paper.TimeVertex

/-! # Bounded quantifiers, counts, and maxima on ordered vertex sets -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Recognize (labels)
namespace Reduction
variable {I J K : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
  [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)] [∀ x, Fintype (K x)] [∀ x, LinearOrder (K x)]
  {i j : ∀ x, I x} {o : ∀ x, J x} {P : ∀ x, I x → Prop}

def Probe (Γ : View X) {I : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
    (P : ∀ x, I x → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, I (v y)},
    Vertex Δ i → Test Δ (fun y => P (v y) (i y))

theorem Probe.pull (p : Probe Γ P) (v : Query Δ Γ) :
    Probe Δ (fun y => P (v y)) := by
  intro Z Θ w i r
  exact p (v.comp w) r

theorem OrderSize.all (r : OrderSize Γ I) (p : Probe Γ P) :
    Test Γ fun x => ∀ i, P x i := by
  refine (r.brief.allFin (S:=fun x j => P x (labels (I x) j)) ?_).congr fun x => ?_
  · intro Y Δ v j a
    exact p v (.label a)
  exact (labels (I x)).surjective.forall.symm

theorem OrderSize.spec (r : OrderSize Γ I) (p : Probe Γ (fun x j => i x=j)) :
    Vertex Γ i := by
  have s : Index Γ (fun x => (labels (I x)).symm (i x)) := by
    apply r.brief.specIndex
    intro Y Δ v j a
    exact (p v (.label a)).congr fun y => by
      dsimp only
      symm
      rw [← (labels (I (v y))).injective.eq_iff,Equiv.apply_symm_apply]
  exact s.can.congr fun _ => (vertex_index _).symm

theorem OrderSize.sum {u : ∀ x, I x → ℕ} (r : OrderSize Γ I)
    (p : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, I (v y)},
      Vertex Δ i → Can Δ fun y => u (v y) (i y)) : Can Γ (fun x => ∑ i, u x i) := by
  refine (r.brief.sumFin (u:=fun x j => u x (labels (I x) j)) ?_).congr fun x => ?_
  · intro Y Δ v j a
    exact p v (.label a)
  exact Equiv.sum_comp (labels (I x)) (u x)

theorem OrderSize.count (r : OrderSize Γ I) (p : Probe Γ P) [∀ x, DecidablePred (P x)] :
    Brief Γ fun x => (univ.filter (P x)).card := by
  refine ⟨?_,r.brief.short.mono fun _ => card_le_univ _⟩
  refine (r.sum (u:=fun x j => bit (P x j)) ?_).congr fun x => ?_
  · intro Y Δ v j t
    exact (p v t).can
  have t (i : I x) : bit (P x i) = if P x i then 1 else 0 := by
    by_cases e : P x i <;> simp [e]
  simp_rw [t]
  rw [← sum_filter]
  simp

theorem OrderSize.sup {u : ∀ x, I x → ℕ} (r : OrderSize Γ I)
    (p : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, I (v y)},
      Vertex Δ i → Can Δ fun y => u (v y) (i y)) : Can Γ (fun x => univ.sup (u x)) := by
  refine (r.brief.supValues (s:=fun x j => u x (labels (I x) j)) ?_).congr fun x => ?_
  · intro Y Δ v j a
    exact p v (.label a)
  apply le_antisymm
  · exact Finset.sup_le fun i _ => le_sup (f:=u x) (mem_univ (labels (I x) i))
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨k,rfl⟩ := (labels (I x)).surjective i
  exact le_sup (f:=fun j => u x (labels (I x) j)) (mem_univ k)

end Reduction

end WilliamsSSE.Paper.Fast
end
