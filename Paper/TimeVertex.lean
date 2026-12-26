import Paper.TimePrimitiveCost

/-! # Access to the increasing enumeration of any finite linear order -/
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

section
variable {L : Type} [Fintype L] [LinearOrder L]

theorem sorted : StrictMono (labels L) := by
  intro i j h
  exact (univ.orderIsoOfFin card_univ).strictMono h

theorem vertex_label (i : Fin (Fintype.card L)) : vertexNo (labels L i) = i.val := by
  rw [← Fin.card_Iio i]
  symm
  refine card_bij (fun j _ => labels L j) ?_ ?_ ?_
  · intro j h
    exact mem_filter.mpr ⟨mem_univ _,sorted (mem_Iio.mp h)⟩
  · exact fun _ _ _ _ h => (labels L).injective h
  intro j h
  obtain ⟨k,rfl⟩ := (labels L).surjective j
  exact ⟨k,mem_Iio.mpr (sorted.lt_iff_lt.mp (mem_filter.mp h).2),rfl⟩

theorem vertex_index (i : L) : vertexNo i = ((labels L).symm i).val := by
  simpa using vertex_label ((labels L).symm i)

theorem vertex_fin {m : ℕ} (i : Fin m) : vertexNo i=i.val := by
  rw [← Fin.card_Iio i]
  exact congrArg Finset.card (by ext j;simp)

end

def OrderSize (Γ : View X) (I : X → Type) [∀ x, Fintype (I x)] :=
  Brief Γ fun x => Fintype.card (I x)

def Vertex (Γ : View X) {I : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
    (i : ∀ x, I x) := Can Γ fun x => vertexNo (i x)

omit [∀ x, LinearOrder (I x)] in
theorem OrderSize.brief (r : OrderSize Γ I) : Brief Γ fun x => Fintype.card (I x) := r

omit [∀ x, LinearOrder (I x)] in
theorem OrderSize.pull (r : OrderSize Γ I) (v : Query Δ Γ) :
    OrderSize Δ (fun y => I (v y)) := r.brief.pull v

theorem OrderSize.fin (p : Brief Γ n) : OrderSize Γ (fun x => Fin (n x)) :=
  p.congr fun _ => (Fintype.card_fin _).symm

theorem Vertex.can (p : Vertex Γ i) : Can Γ fun x => vertexNo (i x) := p

theorem Vertex.pull (p : Vertex Γ i) (v : Query Δ Γ) :
    Vertex Δ (fun y => i (v y)) := p.can.pull v

theorem Vertex.lt (p : Vertex Γ i) (q : Vertex Γ j) : Test Γ (fun x => i x<j x) :=
  (p.can.lt q.can).congr fun _ => vertexNo_mono.lt_iff_lt

theorem Vertex.eq (p : Vertex Γ i) (q : Vertex Γ j) : Test Γ (fun x => i x=j x) :=
  (p.can.eq q.can).congr fun _ => vertexNo_mono.injective.eq_iff

theorem Vertex.index (p : Vertex Γ i) : Index Γ (fun x => (labels (I x)).symm (i x)) :=
  p.can.congr fun _ => vertex_index _

theorem Vertex.label {k : ∀ x, Fin (Fintype.card (I x))} (p : Index Γ k) :
    Vertex Γ (fun x => labels (I x) (k x)) := p.can.congr fun _ => (vertex_label _).symm

theorem Vertex.fin {k : ∀ x, Fin (n x)} (p : Vertex Γ k) : Index Γ k :=
  p.can.congr fun _ => vertex_fin _

theorem Vertex.ofFin {k : ∀ x, Fin (n x)} (p : Index Γ k) : Vertex Γ k :=
  p.can.congr fun _ => (vertex_fin _).symm

end Reduction

end WilliamsSSE.Paper.Fast
end
