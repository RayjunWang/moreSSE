import Paper.Widths

/-!
# Circuits on restricted input domains

Circuits designed on the two input subdomains can both be evaluated on
all inputs. Their outputs on the other branch are immaterial. One
selector per output then gives the desired circuit.
-/
set_option autoImplicit false
noncomputable section

namespace SSEID.Circuit
open Rates
open scoped Classical
variable {A B : ℕ → Type} {S T U : Ports A}
variable {f g d : ∀ n, A n → Bool}

theorem Cheap.pull (π : ∀ n, B n → A n) (h : Cheap S f) :
    Cheap (fun n => read (π n) (S n)) (fun n => f n ∘ π n) := by
  simpa only [Cheap,read_single] using Easy.pull π (show Easy S _ from h)

theorem Cheap.lift (π : ∀ n, B n → A n) {k : ∀ n, B n → Bool}
    (h : Cheap (fun n => read (π n) (S n)) k) :
    ∃ u : ∀ n, A n → Bool, Cheap S u ∧ ∀ n y, u n (π n y) = k n y := by
  obtain ⟨c,hc,h⟩ := h
  have hn (n : ℕ) : ∃ a : Wire (A n), Builds (S n) (single a) (c n) ∧ a ∘ π n = k n := by
    obtain ⟨V,hV,ht⟩ := (h n).lift (π n)
    obtain ⟨a,ha,he⟩ := ht (show k n ∈ single (k n) from rfl)
    exact ⟨_,hV.out (Set.singleton_subset_iff.mpr ha),he⟩
  choose u hu he using hn
  exact ⟨u,⟨c,hc,hu⟩,fun n y => congrFun (he n) y⟩

theorem Cheap.mux (hd : Cheap S d) (hf : Cheap S f) (hg : Cheap S g) :
    Cheap S (fun n x => if d n x then f n x else g n x) := by
  have h := Cheap.gate (· || ·) (Cheap.gate (· && ·) hd hf)
    (Cheap.gate (fun x y => !x && y) hd hg)
  have he : (fun n x => (d n x && f n x || !d n x && g n x)) =
      (fun n x => if d n x then f n x else g n x) := by
    funext n x
    cases d n x <;> simp
  rw [← he]
  exact h

abbrev Part (P : ∀ n, A n → Prop) (n : ℕ) := {x // P n x}
def restrict (S : Ports A) (P : ∀ n, A n → Prop) : Ports (Part P) :=
  fun n => read Subtype.val (S n)

def Test (S : Ports A) (P : ∀ n, A n → Prop) : Prop :=
  Cheap S (fun n x => decide (P n x))

theorem Cheap.split {P : ∀ n, A n → Prop} (hd : Test S P)
    (h : Cheap (restrict S P) (fun n y => f n y.val))
    (k : Cheap (restrict S (fun n x => ¬P n x)) (fun n y => f n y.val)) :
    Cheap S f := by
  obtain ⟨u,hu,he⟩ := Cheap.lift (A:=A) (B:=Part P) (S:=S) (fun _ => Subtype.val) h
  obtain ⟨v,hv,hv'⟩ := Cheap.lift (A:=A) (B:=Part (fun n x => ¬ P n x))
    (S:=S) (fun _ => Subtype.val) k
  have hm := Cheap.mux hd hu hv
  convert hm using 1
  funext n x
  by_cases hp : P n x
  · simpa only [hp,decide_true,if_true] using (he n ⟨x,hp⟩).symm
  · simpa only [hp,decide_false,Bool.false_eq_true,if_false] using (hv' n ⟨x,hp⟩).symm

theorem Easy.split {P : ∀ n, A n → Prop} (ht : Narrow T) (hd : Test S P)
    (h : Easy (restrict S P) (restrict T P))
    (k : Easy (restrict S (fun n x => ¬P n x)) (restrict T (fun n x => ¬P n x))) :
    Easy S T := by
  apply ht.collect
  intro f hf
  apply Cheap.split hd
  · apply (h.pair (Cheap.const (S:=restrict S P) (fun _ => false))).probe
    intro n
    rcases hf n with hp|hp
    · exact .inl ⟨_,hp,rfl⟩
    · rw [hp]
      exact .inr rfl
  · apply (k.pair (Cheap.const (S:=restrict S (fun n x => ¬P n x)) (fun _ => false))).probe
    intro n
    rcases hf n with hp|hp
    · exact .inl ⟨_,hp,rfl⟩
    · rw [hp]
      exact .inr rfl

theorem Test.const (P : ℕ → Prop) : Test S fun n _ => P n :=
  Cheap.const _

theorem Test.neg {P : ∀ n, A n → Prop} (h : Test S P) : Test S fun n x => ¬ P n x := by
  have ht := Cheap.gate (fun a _ => !a) h h
  simpa [Test] using ht

theorem Test.and {P Q : ∀ n, A n → Prop} (h : Test S P) (k : Test S Q) :
    Test S fun n x => P n x ∧ Q n x := by
  simpa [Test] using Cheap.gate (· && ·) h k

theorem Test.or {P Q : ∀ n, A n → Prop} (h : Test S P) (k : Test S Q) :
    Test S fun n x => P n x ∨ Q n x := by
  simpa [Test] using Cheap.gate (· || ·) h k

end SSEID.Circuit
end
