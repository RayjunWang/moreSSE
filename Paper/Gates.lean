import Mathlib.Data.Set.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Lattice

/-!
# Boolean circuits on an arbitrary input domain

A wire is a Boolean function on the input domain. A gate computes any
binary Boolean function of earlier wires. This semantics allows a domain
of well-formed inputs. The circuit may have arbitrary values off the
domain. The two constant wires and all input projections are free.
-/
set_option autoImplicit false

namespace SSEID.Circuit
abbrev Wire (X : Type) := X → Bool
abbrev Code (X : Type) := Set (Wire X)

variable {X Y Z : Type}
def read (f : X → Y) (S : Code Y) : Code X := Set.image (· ∘ f) S
def single (b : Wire X) : Code X := {b}
def constants (X : Type) : Code X := Set.range (fun b : Bool => fun _ : X => b)

theorem read_id (S : Code X) : read id S = S := Set.image_id _
theorem read_comp (f : X → Y) (g : Y → Z) (S : Code Z) :
    read f (read g S) = read (g ∘ f) S := Set.image_image ..
theorem read_union (f : X → Y) (S T : Code Y) :
    read f (S ∪ T) = read f S ∪ read f T := Set.image_union ..
theorem read_single (f : X → Y) (b : Wire Y) :
    read f (single b) = single (b ∘ f) := Set.image_singleton
theorem read_mono (f : X → Y) {S T : Code Y} (h : S ⊆ T) : read f S ⊆ read f T :=
  Set.image_mono h

/-- Register contents after appending c two-input Boolean gates. -/
inductive Run (S : Code X) : Code X → ℕ → Prop where
  | start : Run S (S ∪ constants X) 0
  | append {U : Code X} {c : ℕ} (h : Run S U c) {a b : Wire X}
      (ha : a ∈ U) (hb : b ∈ U) (op : Bool → Bool → Bool) :
      Run S (insert (fun x => op (a x) (b x)) U) (c+1)

variable {S T U V : Code X} {c d : ℕ}

namespace Run

theorem contains (h : Run S T c) : S ∪ constants X ⊆ T := by
  induction h with
  | start => exact Set.Subset.rfl
  | append _ _ _ _ ih => exact ih.trans (Set.subset_insert ..)

theorem input (h : Run S T c) : S ⊆ T := Set.subset_union_left.trans h.contains

/-- Append a circuit whose inputs are already available. -/
theorem chain (h : Run S T c) (k : Run U V d) (hu : U ⊆ T) :
    ∃ W : Code X, Run S W (c+d) ∧ T ⊆ W ∧ V ⊆ W := by
  induction k with
  | start =>
    exact ⟨T,h,Set.Subset.rfl,Set.union_subset hu (Set.subset_union_right.trans h.contains)⟩
  | @append A i _ a b ha hb op ih =>
    obtain ⟨W,hw,ht,hA⟩ := ih
    exact ⟨_,hw.append (hA ha) (hA hb) op,ht.trans (Set.subset_insert ..),
      Set.insert_subset_insert hA⟩

theorem pull (f : Y → X) (h : Run S T c) :
    ∃ V, Run (read f S) V c ∧ read f T ⊆ V := by
  induction h with
  | start =>
    refine ⟨_,.start,?_⟩
    rw [read_union]
    apply Set.union_subset_union_right
    rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨b,rfl⟩
  | @append A i _ a b ha hb op ih =>
    obtain ⟨V,hv,hA⟩ := ih
    refine ⟨_,hv.append (hA (Set.mem_image_of_mem _ ha))
      (hA (Set.mem_image_of_mem _ hb)) op,?_⟩
    unfold read
    rw [Set.image_insert_eq]
    exact Set.insert_subset_insert hA

/-- Gates on a subdomain extend at the same cost. -/
theorem lift (f : X → Y) {B : Code Y} (h : Run (read f B) T c) :
    ∃ V, Run B V c ∧ T ⊆ read f V := by
  induction h with
  | start =>
    refine ⟨_,.start,?_⟩
    rw [read_union]
    apply Set.union_subset_union_right
    rintro _ ⟨b,rfl⟩
    exact ⟨_,⟨b,rfl⟩,rfl⟩
  | @append A i _ a b ha hb op ih =>
    obtain ⟨V,hv,hA⟩ := ih
    obtain ⟨a',ha',rfl⟩ := hA ha
    obtain ⟨b',hb',rfl⟩ := hA hb
    refine ⟨_,hv.append ha' hb' op,?_⟩
    unfold read
    rw [Set.image_insert_eq]
    exact Set.insert_subset_insert hA

end Run

/-- At most c gates simultaneously supply every output wire in T. -/
def Builds (S T : Code X) (c : ℕ) : Prop := ∃ U n, Run S U n ∧ n ≤ c ∧ T ⊆ U

namespace Builds

theorem given (h : T ⊆ S) : Builds S T 0 :=
  ⟨_,_,.start,le_rfl,h.trans Set.subset_union_left⟩
theorem const (a : Bool) : Builds S (single fun _ => a) 0 :=
  ⟨_,_,.start,le_rfl,Set.singleton_subset_iff.mpr (.inr ⟨a,rfl⟩)⟩

theorem out (h : Builds S T c) (k : U ⊆ T) : Builds S U c := by
  obtain ⟨_,_,hr,hl,ht⟩ := h
  exact ⟨_,_,hr,hl,k.trans ht⟩
theorem bound (h : Builds S T c) (hcd : c ≤ d) : Builds S T d := by
  obtain ⟨_,_,hr,hl,ht⟩ := h
  exact ⟨_,_,hr,hl.trans hcd,ht⟩

theorem continueWith (h : Builds S T c) (k : Builds (S ∪ T) U d) :
    Builds S (T ∪ U) (c+d) := by
  obtain ⟨_,_,hr,hl,ht⟩ := h
  obtain ⟨_,_,hr',hl',hu⟩ := k
  obtain ⟨_,hw,hi,hv⟩ := hr.chain hr' (Set.union_subset hr.input ht)
  exact ⟨_,_,hw,Nat.add_le_add hl hl',Set.union_subset (ht.trans hi) (hu.trans hv)⟩

theorem seq (h : Builds S T c) (k : Builds T U d) : Builds S U (c+d) := by
  obtain ⟨_,_,hr,hl,ht⟩ := h
  obtain ⟨_,_,hr',hl',hu⟩ := k
  obtain ⟨_,hw,_,hv⟩ := hr.chain hr' ht
  exact ⟨_,_,hw,Nat.add_le_add hl hl',hu.trans hv⟩

theorem weaken (h : Builds S T c) (k : S ⊆ U) : Builds U T c := by
  simpa using (given k).seq h

theorem pair (h : Builds S T c) (k : Builds S U d) : Builds S (T ∪ U) (c+d) :=
  h.continueWith (k.weaken Set.subset_union_left)

theorem pull (f : Y → X) (h : Builds S T c) : Builds (read f S) (read f T) c := by
  obtain ⟨_,_,hr,hl,ht⟩ := h
  obtain ⟨_,hv,hv'⟩ := hr.pull f
  exact ⟨_,_,hv,hl,(read_mono f ht).trans hv'⟩

theorem lift (f : X → Y) {B : Code Y} (h : Builds (read f B) T c) :
    ∃ V, Builds B V c ∧ T ⊆ read f V := by
  obtain ⟨_,_,hr,hl,ht⟩ := h
  obtain ⟨_,hv,hv'⟩ := hr.lift f
  exact ⟨_,⟨_,_,hv,hl,Set.Subset.rfl⟩,ht.trans hv'⟩

theorem gate {a b : Wire X} (op : Bool → Bool → Bool) (h : Builds S (single a) c)
    (k : Builds S (single b) d) :
    Builds S (single fun x => op (a x) (b x)) (c+d+1) := by
  obtain ⟨_,_,hr,hl,ht⟩ := h.pair k
  exact ⟨_,_,hr.append (ht (.inl rfl)) (ht (.inr rfl)) op,
    Nat.succ_le_succ hl,Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

end Builds
end SSEID.Circuit
