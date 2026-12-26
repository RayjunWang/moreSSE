import Paper.TimeOrderSum

/-! # Renumbering an induced order by counts of predecessors -/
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

variable [∀ x, DecidablePred (P x)]

theorem OrderSize.subtype (r : OrderSize Γ I) (p : Probe Γ P) :
    OrderSize Γ (fun x => Subtype (P x)) :=
  (r.count p).congr fun _ => (Fintype.card_subtype _).symm

section
variable {L : Type} [Fintype L] [LinearOrder L] {S : L → Prop} [DecidablePred S]

theorem vertex_sub (i : Subtype S) :
    vertexNo i = (univ.filter (fun j => S j ∧ j < i.val)).card := by
  unfold vertexNo
  refine card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j a
    exact mem_filter.mpr ⟨mem_univ _,j.property,(mem_filter.mp a).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  intro j h
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  exact ⟨⟨j,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩

end

theorem OrderSize.ordinal (r : OrderSize Γ I) (p : Probe Γ P) (s : Vertex Γ i) :
    Brief Γ fun x => (univ.filter (fun j => P x j ∧ j < i x)).card := by
  apply r.count
  intro Y Δ v j t
  exact (p v t).and (t.lt (s.pull v))

theorem Vertex.mk {t : ∀ x, Subtype (P x)}
    (r : OrderSize Γ I) (p : Probe Γ P) (s : Vertex Γ (fun x => (t x).val)) :
    Vertex Γ t := (r.ordinal p s).can.congr fun _ => (vertex_sub _).symm

theorem Vertex.val {t : ∀ x, Subtype (P x)} (s : Vertex Γ t)
    (r : OrderSize Γ I) (p : Probe Γ P) : Vertex Γ fun x => (t x).val := by
  apply r.spec
  intro Y Δ v j a
  have w := (r.pull v).ordinal (p.pull v) a
  refine ((p v a).and ((s.can.pull v).eq w.can)).congr fun y => ?_
  constructor
  · rintro ⟨h,b⟩
    have q : t (v y) = ⟨j y,h⟩ := vertexNo_mono.injective (b.trans (vertex_sub (S:=P (v y)) ⟨j y,h⟩).symm)
    exact congrArg Subtype.val q
  · intro e
    rw [← e]
    exact ⟨(t _).property,vertex_sub _⟩

end Reduction

end WilliamsSSE.Paper.Fast
end
