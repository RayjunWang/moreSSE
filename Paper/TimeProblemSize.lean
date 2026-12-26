import Paper.TimeProblemStep

/-! # Uniform bit bound for every encoded intermediate triple -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Prescription (Stage Width height total)
namespace Reduction
variable {C D : X → Problem} {d r k : X → ℕ}

theorem height_tiny (p : Tiny n d) (h : Tiny n a) : Tiny n fun x => height (d x) (a x) :=
  ((((p.add h).add (.const 2)).mul p).add (p.add h)).add (.const 1)

theorem code_bound (p : Tiny n d) (h : Tiny n a) (t : Tiny n b)
    (e : ∀ x, (C x).Sized (d x) (a x) (b x)) :
    Small n fun x => (C x).code := by
  have left : Tiny n (fun x => Fintype.card (C x).I) :=
    p.mono fun x => (Nat.le_add_right ..).trans (e x).dim
  have right : Tiny n (fun x => Fintype.card (C x).J) :=
    p.mono fun x => (Nat.le_add_left ..).trans (e x).dim
  have u := height_tiny p h
  have v : Tiny n fun x => total (d x) (a x) (b x) (d x) := t.add ((p.add u).mul p)
  unfold Problem.code
  refine left.small.pair (right.small.pair ((bounded_buffer left left u ?_).pair
    ((bounded_buffer right right u ?_).pair (bounded_buffer left right v ?_))))
  · intro x i j
    obtain ⟨_,q⟩ := e x
    exact Prescription.cast_width q.sizes.1 _ _
  · intro x i j
    obtain ⟨_,q⟩ := e x
    exact Prescription.cast_width q.sizes.2.1 _ _
  · intro x i j
    obtain ⟨_,q⟩ := e x
    exact q.sizes.2.2 _ _

theorem width_iff {L M : Type} [Fintype L] [Fintype M] [LinearOrder L] [LinearOrder M]
    {U : Matrix L M ℤ} {b : ℕ} (h : Pivot.Small b (array U)) : Width U b := by
  intro i j
  obtain ⟨u,rfl⟩ := (Recognize.labels L).surjective i
  obtain ⟨v,rfl⟩ := (Recognize.labels M).surjective j
  exact h u v

theorem Ready.sizes (p : Ready Γ C) :
    ∃ a b, Short Γ a ∧ Short Γ b ∧ ∀ x, (C x).Sized (C x).dim (a x) (b x) := by
  have s := p.input.rows.brief
  have t := p.input.cols.brief
  obtain ⟨a,h,e⟩ := p.input.left.numbered.limit s s
  obtain ⟨b,r,u⟩ := p.input.right.numbered.limit t t
  obtain ⟨k,w,v⟩ := p.input.mat.numbered.limit s t
  refine ⟨_,_,h.add r,w,fun x => ⟨0,Prescription.start ?_ ?_ (width_iff (v x)) le_rfl⟩⟩
  · intro i j
    simpa using width_iff ((e x).weaken (Nat.le_add_right (a x) (b x))) i j
  · intro i j
    simpa using width_iff ((u x).weaken (Nat.le_add_left (b x) (a x))) i j

end Reduction

end WilliamsSSE.Paper.Fast
end
