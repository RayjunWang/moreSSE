import Paper.LinearSpan

/-! # The slice with homogenizing coordinate one -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.LinearSets
open Finset
variable {I J K : Type} {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


abbrev Ext (I : Type) := Option I → ℕ

def degree0 (s : Finset (Ext I)) := s.filter fun z => z none = 0
def degree1 (s : Finset (Ext I)) := s.filter fun z => z none = 1
def slice [Fintype I] (s : Finset (Ext I)) : ListOf (Ext I) :=
  (degree1 s).image fun b => (b,degree0 s)

variable {s : Finset (Ext I)} {x : Ext I}

theorem span_zero (p : Span s x) (h : x none = 0) : Span (degree0 s) x := by
  induction p with
  | zero => exact .zero
  | gen a => exact .gen (mem_filter.mpr ⟨a,h⟩)
  | add _ _ b c =>
    simp at h
    exact (b h.1).add (c h.2)

theorem span_one (p : Span s x) (h : x none = 1) :
    ∃ b ∈ degree1 s, ∃ y, Span (degree0 s) y ∧ b+y = x := by
  induction p with
  | zero => simp at h
  | @gen a q => exact ⟨a,mem_filter.mpr ⟨q,h⟩,0,.zero,add_zero _⟩
  | @add u v p q a b =>
    rw [Pi.add_apply] at h
    by_cases e : u none = 0
    · obtain ⟨z,i,y,t,rfl⟩ := b (by omega)
      exact ⟨z,i,y+u,t.add (span_zero p e),by ac_rfl⟩
    obtain ⟨z,i,y,t,rfl⟩ := a (by omega)
    exact ⟨z,i,y+v,t.add (span_zero q (by omega)),(add_assoc _ _ _).symm⟩

theorem base_span (p : Span (degree0 s) x) : Span s x ∧ x none = 0 := by
  induction p with
  | zero => exact ⟨.zero,rfl⟩
  | gen a =>
    obtain ⟨q,v⟩ := mem_filter.mp a
    exact ⟨.gen q,v⟩
  | add _ _ u v => exact ⟨u.1.add v.1,by rw [Pi.add_apply,u.2,v.2,zero_add]⟩

theorem slice_iff [Fintype I] : Member (slice s) x ↔ Span s x ∧ x none = 1 := by
  constructor
  · rintro ⟨z,q,y,t,rfl⟩
    obtain ⟨u,p,rfl⟩ := mem_image.mp q
    obtain ⟨v,g⟩ := mem_filter.mp p
    obtain ⟨b,a⟩ := base_span (s:=s) t
    exact ⟨(Span.gen v).add b,by change (u+y) none = 1;rw [Pi.add_apply,g,a,add_zero]⟩
  · rintro ⟨q,h⟩
    obtain ⟨z,p,y,u,rfl⟩ := span_one q h
    exact ⟨_,mem_image_of_mem (fun b => (b,degree0 s)) p,y,u,rfl⟩

end WilliamsSSE.Paper.LinearSets
