import Paper.WordBits

/-!
# Failure, optional responses, and state transitions

An absent value has a false tag and zero data bits. A present value
has a true tag followed by the data. This encoding needs no default.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates
open scoped Classical

variable {A B C : ℕ → Type} {S : Ports A} {Q : Ports B} {R : Ports C}
variable {f : ∀ n, A n → Option (B n)}

def opt (Q : Ports B) : Ports (fun n => Option (B n)) :=
  fun n => single Option.isSome ∪ (fun b a => a.any b) '' Q n

theorem Narrow.opt (h : Narrow Q) : Narrow (Circuit.opt Q) := by
  apply Narrow.pair (one (fun _ => Option.isSome))
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun n => ?_⟩
  obtain ⟨l,hl,ht⟩ := h n
  exact ⟨l.image (fun b (a : Option (B n)) => a.any b),Finset.card_image_le.trans hl,
    by rw [Finset.coe_image]; exact Set.image_mono ht⟩

theorem Gets.some {g : ∀ n, A n → B n} (h : Gets S Q g) :
    Gets S (opt Q) (fun n x => Option.some (g n x)) := by
  have hm := Easy.pair (Cheap.const (S:=S) (fun _ => true)) h
  apply hm.out
  rintro n _ ⟨w,hw,rfl⟩
  rcases hw with hw|⟨b,hb,rfl⟩
  · change w = Option.isSome at hw
    rw [hw]
    exact .inl rfl
  · exact .inr ⟨b,hb,rfl⟩

theorem Gets.tag (h : Gets S (opt Q) f) :
    Test S (fun n x => (f n x).isSome = true) :=
  (h.probe (b:=fun _ => Option.isSome) (fun _ => .inl rfl)).test

private theorem present {X : Type} (a : Option X) (w : X → Bool) (h : a.isSome = true) :
    a.any w = w (a.get h) := by cases a <;> first | rfl | contradiction

private theorem get_eq {X : Type} (a : Option X) (b : X) (h : a.isSome = true) :
    a.get h = a.getD b := by cases a <;> first | rfl | contradiction

theorem Gets.need (h : Gets S (opt Q) f) (ok : ∀ n x, (f n x).isSome = true) :
    Gets S Q (fun n x => (f n x).get (ok n x)) := by
  apply Easy.out h
  rintro n _ ⟨w,hw,rfl⟩
  refine ⟨_,.inr ⟨_,hw,rfl⟩,?_⟩
  funext x
  exact present (f n x) w (ok n x)

theorem Gets.defaulted (hq : Narrow Q) (h : Gets S (opt Q) f) (v : ∀ n, B n) :
    Gets S Q (fun n x => (f n x).getD (v n)) := by
  apply split hq h.tag
  · have hg := (h.restrictTo (fun n x => (f n x).isSome = true)).need
      (fun _ x => x.property)
    apply hg.congr
    intro n x
    exact get_eq _ _ x.property
  · apply (fixed (S:=restrict S (fun n x => ¬(f n x).isSome = true)) (Q:=Q) v).congr
    intro n x
    have hno := Option.not_isSome_iff_eq_none.mp x.property
    simp only [hno,Option.getD_none]

theorem Gets.casesOpt [∀ n, Nonempty (B n)]
    {z : ∀ n, A n → C n} {k : ∀ n, A n → B n → C n}
    (hq : Narrow Q) (hr : Narrow R) (h : Gets S (opt Q) f)
    (hz : Gets S R z) (hk : ∀ g : ∀ n, A n → B n,
      Gets S Q g → Gets S R (fun n x => k n x (g n x))) :
    Gets S R (fun n x => (f n x).elim (z n x) (k n x)) := by
  let b := fun n => Classical.choice (inferInstance : Nonempty (B n))
  apply (ite hr h.tag (hk _ (h.defaulted hq b)) hz).congr
  intro n x
  cases f n x <;> rfl

theorem Gets.bind [∀ n, Nonempty (B n)] {k : ∀ n, A n → B n → Option (C n)}
    (hq : Narrow Q) (hr : Narrow R) (h : Gets S (opt Q) f)
    (hk : ∀ g : ∀ n, A n → B n,
      Gets S Q g → Gets S (opt R) (fun n x => k n x (g n x))) :
    Gets S (opt R) (fun n x => (f n x).bind (k n x)) := by
  apply (h.casesOpt (k:=k) hq hr.opt (fixed (fun _ => none)) hk).congr
  intro n x
  cases f n x <;> rfl

theorem Gets.map [∀ n, Nonempty (B n)] {k : ∀ n, A n → B n → C n}
    (hq : Narrow Q) (hr : Narrow R) (h : Gets S (opt Q) f)
    (hk : ∀ g : ∀ n, A n → B n,
      Gets S Q g → Gets S R (fun n x => k n x (g n x))) :
    Gets S (opt R) (fun n x => (f n x).map (k n x)) := by
  apply (h.casesOpt (k:=fun n x a => Option.some (k n x a))
    hq hr.opt (fixed (fun _ => none)) (fun g hg => (hk g hg).some)).congr
  intro n x
  cases f n x <;> rfl

end SSEID.Circuit
end
