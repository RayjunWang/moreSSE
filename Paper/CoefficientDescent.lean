import Paper.ScanExact

/-! # Lifting the kernel of a principal reduction through a quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}

theorem onto_words (s : Function.Surjective f) : Function.Surjective (push f) := by
  intro y
  obtain ⟨_,h⟩ := word y
  induction h with
  | one => exact ⟨1,map_one _⟩
  | @root i j _ a =>
    obtain ⟨x,rfl⟩ := s a
    exact ⟨root i j x,push_root ..⟩
  | mul _ _ ih jk =>
    obtain ⟨u,rfl⟩ := ih
    obtain ⟨v,rfl⟩ := jk
    exact ⟨u*v,map_mul ..⟩

theorem in_kernel (s : Function.Surjective f) (H : Subgroup (St R)) [H.Normal]
    (r : ∀ i j : ℕ, i ≠ j → ∀ x : R, f x=0 → root i j x ∈ H)
    (e : push f z=1) : z ∈ H := by
  let q := QuotientGroup.mk' H
  have h : ∀ i j x y, f x=f y → q (root i j x) = q (root i j y) := by
    intro i j x y xy
    by_cases ij : i=j
    · subst j;rw [diag,diag]
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul,← rneg ij,← radd ij,← sub_eq_add_neg]
    exact (QuotientGroup.eq_one_iff _).mpr (r _ _ ij _ (by rw [map_sub,xy,sub_self]))
  obtain ⟨a,b⟩ := descends_through q f s h
  apply (QuotientGroup.eq_one_iff z).mp
  change q z = 1
  rw [← b,MonoidHom.comp_apply,e,map_one]

def killIdeal (η : R) : R →+* R ⧸ Ideal.span {η} := Ideal.Quotient.mk _

theorem kills (η x : R) : killIdeal η x=0 ↔ η ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem lift_word {d : S →+* T} (s : Function.Surjective f)
    (onto : Function.Surjective d) (ker : ∀ x, d x=0 → f η ∣ x)
    {w : St S} (e : push d w = 1) :
    ∃ z : St R, push (killIdeal η) z=1 ∧ push f z=w := by
  let H := (push (killIdeal η)).ker.map (push f)
  have : H.Normal := Subgroup.Normal.map (MonoidHom.normal_ker _) _ (onto_words s)
  change w ∈ H
  apply in_kernel onto H _ e
  intro i j ij x h
  obtain ⟨a,rfl⟩ := ker x h
  obtain ⟨b,rfl⟩ := s a
  refine ⟨root i j (η*b),?_,by rw [push_root,map_mul]⟩
  change push (killIdeal η) (root i j (η*b)) = 1
  rw [push_root,(kills _ _).mpr (dvd_mul_right _ _),rzero ij]

end WilliamsSSE.Paper.Coefficients
end
