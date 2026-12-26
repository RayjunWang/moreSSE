import Paper.CentralPrime
import Paper.CentralBound

/-! # Bounding the unit rank by real root separation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}
open NumberField NumberField.InfinitePlace
variable {q : ℚ[X]} {m : ℕ} {K : Type} [Field K] [NumberField K]

theorem Relation.apply {S : Type} [CommRing S] (f : R →+* S)
    (h : Relation g z) : Relation g (f z) := by
  rw [Relation,← map_pow,h,map_sum]
  simp only [map_mul,map_pow,map_intCast]

theorem Relation.reflect {S : Type} [CommRing S] (f : R →+* S) (i : Function.Injective f)
    (h : Relation g (f z)) : Relation g z := by
  apply i
  rw [map_pow,map_sum]
  simp only [map_mul,map_pow,map_intCast]
  exact h

theorem Free.reflect {S : Type} [CommRing S] (f : R →+* S)
    (h : Free n (f z)) : Free n z := by
  intro c e
  apply h c
  have t := congrArg f e
  simpa only [map_sum,map_mul,map_pow,map_intCast,map_zero] using t

def Few (g : Fin n → ℤ) (m : ℕ) : Prop :=
  ∃ f : ℝ → Fin m, ∀ x y : ℝ, Relation g x → Relation g y → f x=f y → x=y

theorem place_count [Fact (Irreducible q)] (w : Few g m) (v : Relation g (AdjoinRoot.root q)) :
    nrRealPlaces (AdjoinRoot q) ≤ m := by
  classical
  obtain ⟨f,r⟩ := w
  let T := {φ : AdjoinRoot q →+* ℂ // ComplexEmbedding.IsReal φ}
  let t (φ : T) := φ.property.embedding (AdjoinRoot.root q)
  have inj : Function.Injective (f ∘ t) := by
    intro a b e
    have h := r (t a) (t b) (v.apply a.property.embedding) (v.apply b.property.embedding) e
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
    rw [← a.property.coe_embedding_apply,← b.property.coe_embedding_apply]
    exact congrArg Complex.ofReal h
  rw [← card_real_embeddings,← Fintype.card_fin m]
  exact Fintype.card_le_of_injective _ inj

theorem places_rank (s : nrRealPlaces K ≤ m) (k : Module.finrank ℚ K=n)
    (e : n+m ≤ 2*(d+1)) : NumberField.Units.rank K ≤ d := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  have := card_add_two_mul_card_eq_rank K
  omega


end WilliamsSSE.Paper.Central
end

