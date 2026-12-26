import Paper.Parallel

/-!
# Polynomial width and a bit-by-bit construction principle
-/
set_option autoImplicit false
namespace SSEID.Circuit
noncomputable section
open Rates
open scoped Classical
variable {X Y : Type} {A B : ℕ → Type} {S T U : Ports A} {a b : ℕ}

def Width (s : Code X) (k : ℕ) : Prop :=
  ∃ l : Finset (Wire X), l.card ≤ k ∧ s ⊆ ↑l
def Narrow (T : Ports A) : Prop := ∃ c, Poly c ∧ ∀ n, Width (T n) (c n)

namespace Width
variable {s t : Code X}

theorem one (f : Wire X) : Width (single f) 1 :=
  ⟨{f},by simp,by simp [single]⟩

theorem sub (h : Width s a) (k : t ⊆ s) : Width t a := by
  obtain ⟨l,hl,hs⟩ := h
  exact ⟨l,hl,k.trans hs⟩

theorem pair (h : Width s a) (k : Width t b) : Width (s ∪ t) (a+b) := by
  obtain ⟨l,hl,hs⟩ := h
  obtain ⟨m,hm,ht⟩ := k
  exact ⟨l ∪ m,(Finset.card_union_le ..).trans (Nat.add_le_add hl hm),
    by rw [Finset.coe_union]; exact Set.union_subset_union hs ht⟩

theorem pull (f : Y → X) (h : Width s a) : Width (read f s) a := by
  obtain ⟨l,hl,hs⟩ := h
  exact ⟨l.image (· ∘ f),Finset.card_image_le.trans hl,
    by rw [Finset.coe_image]; exact read_mono f hs⟩

theorem many {J : Type} [Fintype J] {t : J → Code X} (h : ∀ j, Width (t j) a) :
    Width (⋃ j, t j) (Fintype.card J * a) := by
  choose l hl hs using h
  refine ⟨Finset.univ.biUnion l,?_,?_⟩
  · calc
      _ ≤ ∑ i : J, (l i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : J, a := Finset.sum_le_sum fun i _ => hl i
      _ = _ := by simp
  · intro f hf
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hf
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hs j hj⟩

theorem enumerate (h : Width s a) : ∃ l : Finset (Wire X), l.card ≤ a ∧ s = ↑l := by
  obtain ⟨l,hl,hs⟩ := h
  refine ⟨l.filter (· ∈ s), (Finset.card_filter_le ..).trans hl,?_⟩
  ext f
  exact ⟨fun hf => Finset.mem_filter.mpr ⟨hs hf,hf⟩,fun h => (Finset.mem_filter.mp h).2⟩

end Width

namespace Narrow

theorem one (f : ∀ n, Wire (A n)) : Narrow (A:=A) (fun n => single (f n)) :=
  ⟨_,poly_const 1,fun _ => Width.one _⟩

theorem sub (h : Narrow S) (k : ∀ n, T n ⊆ S n) : Narrow T := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨_,hc,fun n => (h n).sub (k n)⟩

theorem pair (h : Narrow S) (k : Narrow T) : Narrow (fun n => S n ∪ T n) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  exact ⟨_,hc.add hd,fun n => (h n).pair (k n)⟩

theorem pull (f : ∀ n, B n → A n) (h : Narrow S) :
    Narrow (fun n => read (f n) (S n)) := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨_,hc,fun n => (h n).pull (f n)⟩

end Narrow

theorem Easy.probe (h : Easy S T) {f : ∀ n, Wire (A n)}
    (k : ∀ n, f n ∈ T n) : Cheap S f :=
  h.out fun n => Set.singleton_subset_iff.mpr (k n)

/-- If each output can be computed with polynomially many gates and the
number of outputs is polynomial, a joint circuit suffices. When some
sets of required wires are empty a zero wire supplies a default. -/
theorem Narrow.collect (ht : Narrow T)
    (h : ∀ f : ∀ n, Wire (A n), (∀ n, f n ∈ T n ∨ f n = fun _ => false) → Cheap S f) :
    Easy S T := by
  obtain ⟨c,hc,hc'⟩ := ht
  choose l hl hs using fun n => ((hc' n).pair (Width.one (fun _ => false))).enumerate
  have : ∀ n, Nonempty ↥(l n) := fun n =>
    ⟨⟨_,show (fun _ => false) ∈ (↑(l n) : Code (A n)) from by rw [← hs]; exact .inr rfl⟩⟩
  have hp : Poly (fun n => Fintype.card ↥(l n)) :=
    (hc.add (poly_const 1)).of_bound (fun n => by simpa using hl n)
  have hh : Easy S (fun n => ⋃ k : ↥(l n), single k.val) := by
    apply Easy.all (fun n (k : ↥(l n)) => single k.val) hp
    intro j
    refine h (fun n => (j n).val) (fun n => ?_)
    have hj : (j n).val ∈ (↑(l n) : Code (A n)) := (j n).property
    rw [← hs] at hj
    exact hj
  apply hh.out
  intro n f hf
  have hmem : f ∈ (↑(l n) : Code (A n)) := by rw [← hs]; exact .inl hf
  exact Set.mem_iUnion.mpr ⟨⟨_,hmem⟩,rfl⟩

theorem Narrow.hardwire {f : ∀ n, A n → B n} {Q : Ports B} (hQ : Narrow Q)
    (h : ∀ n (x y : A n), f n x = f n y) :
    Easy S (fun n => read (f n) (Q n)) := by
  apply (hQ.pull f).collect
  intro w hw
  have hc (n : ℕ) : ∃ b, w n = fun _ => b := by
    by_cases hA : Nonempty (A n)
    · obtain ⟨x⟩ := hA
      refine ⟨w n x,funext fun y => ?_⟩
      rcases hw n with ⟨a,_,he⟩|he
      · simp only [← he,Function.comp_apply,h n y x]
      · rw [he]
    · exact ⟨false,funext fun x => (hA ⟨x⟩).elim⟩
  choose b hb using hc
  exact (funext hb).symm ▸ (Cheap.const (S:=S) b)

end
end SSEID.Circuit
