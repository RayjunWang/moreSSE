import Paper.Gates
import Paper.Lengths

/-!
# Bounding circuit size uniformly over finite choices of advice

A maximum is attained at each size. Hence polynomial size for every
sequence of choices gives one polynomial bound for all choices. In
particular, polynomially many output bits can be built simultaneously.
-/
set_option autoImplicit false
noncomputable section

namespace SSEID
namespace Rates
open Filter
variable {s t : ℕ → ℕ}

theorem Poly.of_bound (h : Poly s) (k : ∀ n, t n ≤ s n) : Poly t := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.mono fun n hn => (k n).trans hn⟩

theorem poly_const (k : ℕ) : Poly (fun _ => k) := by
  refine ⟨1,?_⟩
  simpa using (eventually_ge_atTop k)

theorem Poly.add (hs : Poly s) (ht : Poly t) : Poly (fun n => s n + t n) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  refine ⟨max a b + 1,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 2] with n hs ht hn
  rw [pow_succ]
  have hn' : 0 < n := by omega
  calc
    _ ≤ n^(max a b) + n^(max a b) :=
      Nat.add_le_add (hs.trans (Nat.pow_le_pow_right hn' (le_max_left ..)))
        (ht.trans (Nat.pow_le_pow_right hn' (le_max_right ..)))
    _ ≤ _ := by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hn

end Rates

namespace Circuit
open Rates
open scoped Classical
variable {X K : Type} {S : Code X}

theorem Builds.parallel (T : K → Code X) (c : ℕ) (l : Finset K)
    (h : ∀ k ∈ l, Builds S (T k) c) :
    Builds S (⋃ k ∈ l, T k) (l.card*c) := by
  induction l using Finset.induction_on with
  | empty => simp only [Finset.card_empty, zero_mul,Finset.notMem_empty,
      Set.iUnion_of_empty, Set.iUnion_empty]; exact given (Set.empty_subset _)
  | @insert k l hk ih =>
    rw [Finset.card_insert_of_notMem hk,Nat.add_mul,one_mul]
    have hp := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    apply (hp.pair (h k (Finset.mem_insert_self ..))).out
    intro b hb
    obtain ⟨i,hii⟩ := Set.mem_iUnion.mp hb
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hii
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact .inr hx
    · exact .inl (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩)

theorem Builds.all [Fintype K] (T : K → Code X) (c : ℕ) (h : ∀ k, Builds S (T k) c) :
    Builds S (⋃ k, T k) (Fintype.card K * c) := by
  simpa using Builds.parallel T c Finset.univ (fun k _ => h k)

/-- The index n can include arbitrary nonuniform data chosen in advance.
Only the gate count is measured here. -/
abbrev Ports (X : ℕ → Type) := ∀ n, Code (X n)

variable {A : ℕ → Type}
def Easy (S T : Ports A) : Prop :=
  ∃ c : ℕ → ℕ, Poly c ∧ ∀ n, Builds (S n) (T n) (c n)

def Cheap (S : Ports A) (f : ∀ n, A n → Bool) : Prop :=
  Easy S (fun n => single (f n))

variable {S T U : Ports A}

theorem Easy.given (h : ∀ n, T n ⊆ S n) : Easy S T :=
  ⟨_,poly_const 0,fun n => Builds.given (h n)⟩

theorem Easy.out (h : Easy S T) (k : ∀ n, U n ⊆ T n) : Easy S U := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun n => (h n).out (k n)⟩

theorem Easy.pair (h : Easy S T) (k : Easy S U) : Easy S (fun n => T n ∪ U n) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  exact ⟨_,hc.add hd,fun n => (h n).pair (k n)⟩

theorem Easy.seq (h : Easy S T) (k : Easy T U) : Easy S U := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  exact ⟨_,hc.add hd,fun n => (h n).seq (k n)⟩

theorem Easy.pull {B : ℕ → Type} (f : ∀ n, B n → A n) (h : Easy S T) :
    Easy (fun n => read (f n) (S n)) (fun n => read (f n) (T n)) := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨_,hc,fun n => (h n).pull (f n)⟩

theorem Cheap.const (b : ℕ → Bool) : Cheap S fun n _ => b n :=
  ⟨_,poly_const 0,fun n => Builds.const (b n)⟩

theorem Cheap.input {f : ∀ n, A n → Bool} (h : ∀ n, f n ∈ S n) : Cheap S f :=
  Easy.given fun n => Set.singleton_subset_iff.mpr (h n)

theorem Cheap.gate {f g : ∀ n, A n → Bool} (op : Bool → Bool → Bool)
    (h : Cheap S f) (k : Cheap S g) :
    Cheap S fun n x => op (f n x) (g n x) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  exact ⟨_,(hc.add hd).add (poly_const 1),fun n => Builds.gate op (h n) (k n)⟩

theorem together {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    (s t : ∀ n, J n → Code (A n))
    (h : ∀ j : ∀ n, J n, Easy (fun n => s n (j n)) (fun n => t n (j n))) :
    ∃ c : ℕ → ℕ, Poly c ∧ ∀ n j, Builds (s n j) (t n j) (c n) := by
  have hall (n : ℕ) (j : J n) : ∃ k, Builds (s n j) (t n j) k := by
    let a : ∀ i, J i := Function.update (fun i => Classical.choice (inferInstance : Nonempty (J i))) n j
    obtain ⟨c,_,hc⟩ := h a
    exact ⟨c n,by simpa [a] using hc n⟩
  let m (n : ℕ) (j : J n) := Nat.find (hall n j)
  choose a _ ha using fun n => Finset.exists_max_image Finset.univ (m n) Finset.univ_nonempty
  obtain ⟨c,hc,hh⟩ := h a
  exact ⟨c,hc,fun n j => (Nat.find_spec (hall n j)).bound
    ((ha n j (Finset.mem_univ j)).trans (Nat.find_min' (hall n (a n)) (hh n)))⟩

theorem Easy.all {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    (t : ∀ n, J n → Code (A n)) (hp : Poly fun n => Fintype.card (J n))
    (h : ∀ j : ∀ n, J n, Easy S (fun n => t n (j n))) :
    Easy S (fun n => ⋃ j, t n j) := by
  obtain ⟨c,hc,hh⟩ := together (fun n _ => S n) t h
  exact ⟨_,hp.mul hc,fun n => Builds.all _ _ (hh n)⟩

end Circuit
end SSEID
end
