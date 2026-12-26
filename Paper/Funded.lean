import Paper.OnePeriod
import Paper.Bill
import Paper.FrameGenerators

/-! # The reference cost with the actual prescribed action retained -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay Bridge Phase
open Signed (Mat)
open Orbits Periods Equiv Finset
open scoped Fin.CommRing Fin.NatCast
variable {I : Type} [Fintype I] [DecidableEq I] {m N : ℕ}
  {A : Mat m m} {L : I → Z} {z : Z}
open Detection
variable {δ ε : I → ℕ} {σ τ : Perm I} {u v : Self N A}

structure Tags (N : ℕ) (A : Mat m m) (L : I → Z) where
  mark : ∀ i : Fin N, (W A i).Base → I
  point : ∀ i : Fin N, (W A i).Base → Exact (i.val+1) A
  inj : ∀ i, Function.Injective (mark i)
  power : ∀ i t, L (mark i t) = (Polynomial.X : Z)^(i.val+1)
  origin : ∀ i t, (W A i).origin (point i t) = t

namespace Tags
variable (a : Tags N A L)
omit [Fintype I] [DecidableEq I] in
theorem disjoint {i j : Fin N} (h : i ≠ j) (t : (W A i).Base) (u : (W A j).Base) :
    a.mark i t ≠ a.mark j u := by
  intro e
  have w := a.power i t
  rw [e,a.power] at w
  have d := congrArg Polynomial.natDegree w
  rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X_pow] at d
  exact h (Fin.ext (Nat.succ.inj d.symm))

def Describes (δ : I → ℕ) (σ : Perm I) (u : Self N A) : Prop :=
  ∀ i t, σ.symm (a.mark i t) = a.mark i ((u i).perm t) ∧
    (W A i).move ((u i).e (a.point i t)) (δ (a.mark i t)) = a.point i ((u i).perm t)

def Funded (z : Z) (u : Self N A) : Prop :=
  ∃ (δ : I → ℕ) (σ : Perm I), Booked L z δ σ (- (SG.plan N).value u) ∧ a.Describes δ σ u

omit [Fintype I] [DecidableEq I] in
theorem comp (p : a.Describes δ σ u) (q : a.Describes ε τ v) :
    a.Describes (δ + ε ∘ σ.symm) (τ.trans σ) (times u v) := by
  intro i t
  obtain ⟨b,c⟩ := p i t
  obtain ⟨d,e⟩ := q i ((u i).perm t)
  simp only [times,Iso.perm_comp,Equiv.trans_apply,Pi.add_apply,Function.comp_apply,
    Nat.cast_add,b]
  constructor
  · change τ.symm (σ.symm (a.mark i t)) = _
    rw [b,d]
  change (W A i).move ((v i).e ((u i).e (a.point i t))) _ = _
  rw [← (W A i).add,← (v i).comm,c,e]

theorem join (h : Elementary.layer (refMat L z) 0 = 1)
    (p : a.Funded z u) (q : a.Funded z v) : a.Funded z (times u v) := by
  obtain ⟨δ,σ,b,j⟩ := p
  obtain ⟨ε,τ,c,l⟩ := q
  refine ⟨_,_,?_,a.comp j l⟩
  have eq : (SG.plan N).value (times u v) = (SG.plan N).value u + (SG.plan N).value v :=
    (SG.plan N).value_comp u v
  erw [eq,neg_add]
  exact Booked.add h b c

theorem unit (h : Elementary.layer (refMat L z) 0 = 1) :
    a.Funded z (unitMap N A) := by
  have t : (SG.plan N).value (unitMap N A) = 0 := (SG.plan N).value_zero A
  refine ⟨fun _ => 0,1,by rw [t,neg_zero]; exact Booked.zero h N,?_⟩
  intro i x
  have e : (unitMap N A i).perm x = x := (W A i).origin_base x
  rw [e,Nat.cast_zero,(W A i).start]
  exact ⟨rfl,rfl⟩

end Tags

end WilliamsSSE.Paper.Decoration
end
