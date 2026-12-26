import Paper.Switch

/-!
# Structured encodings and circuit composition
-/
set_option autoImplicit false
noncomputable section

namespace SSEID.Circuit
open Rates
open scoped Classical

variable {A B C J : ℕ → Type} {S T U : Ports A} {Q : Ports B} {D : Ports C}
variable {f g : ∀ n, A n → B n} {v : ∀ n, A n → C n}

def Gets (S : Ports A) (Q : Ports B) (f : ∀ n, A n → B n) :=
  Easy S (fun n => read (f n) (Q n))

namespace Gets

theorem by_wire (h : ∀ n, read (f n) (Q n) ⊆ S n) : Gets S Q f := Easy.given h

theorem input (S : Ports A) : Gets S S (fun _ => id) :=
  by_wire fun _ => (read_id _).subset

theorem fixed (b : ∀ n, B n) : Gets S Q fun n _ => b n := by
  refine ⟨_,poly_const 0,fun n => ⟨_,_,.start,le_rfl,?_⟩⟩
  rintro _ ⟨w,_,rfl⟩
  exact .inr ⟨w (b n),rfl⟩

theorem pull (π : ∀ n, C n → A n) (h : Gets S Q f) :
    Gets (fun n => read (π n) (S n)) Q (fun n => f n ∘ π n) := by
  simpa only [Gets,read_comp] using Easy.pull π (show Easy S _ from h)

theorem restrictTo (P : ∀ n, A n → Prop) (h : Gets S Q f) :
    Gets (restrict S P) Q (fun n x => f n x.val) :=
  h.pull (fun _ => Subtype.val)

theorem during (h : Gets S Q f) (k : Easy T S) : Gets T Q f := k.seq h

theorem comp {w : ∀ n, B n → C n} (k : Gets Q D w) (h : Gets S Q f) :
    Gets S D (fun n x => w n (f n x)) := by
  have e := k.pull f
  exact e.during h

theorem change {R : Ports B} (h : Gets S Q f) (k : ∀ n, R n ⊆ Q n) : Gets S R f :=
  Easy.out h fun n => read_mono (f n) (k n)

theorem congr (h : Gets S Q f) (k : ∀ n x, f n x = g n x) : Gets S Q g :=
  (show f = g from funext fun n => funext (k n)) ▸ h

theorem split {P : ∀ n, A n → Prop} (hw : Narrow Q) (hd : Test S P)
    (h : Gets (restrict S P) Q (fun n x => f n x.val))
    (k : Gets (restrict S (fun n x => ¬P n x)) Q (fun n x => f n x.val)) :
    Gets S Q f := by
  apply Easy.split (hw.pull f) hd
  · have he : restrict (fun n => read (f n) (Q n)) P =
        (fun n => read (fun x : Part P n => f n x.val) (Q n)) :=
      funext fun n => read_comp Subtype.val (f n) (Q n)
    rw [he]
    exact h
  · let R := fun n x => ¬P n x
    have he : restrict (fun n => read (f n) (Q n)) R =
        (fun n => read (fun x : Part R n => f n x.val) (Q n)) :=
      funext fun n => read_comp Subtype.val (f n) (Q n)
    rw [he]
    exact k

theorem ite {P : ∀ n, A n → Prop} [∀ n x, Decidable (P n x)]
    (hw : Narrow Q) (hd : Test S P) (h : Gets S Q f) (k : Gets S Q g) :
    Gets S Q fun n x => if P n x then f n x else g n x := by
  apply split hw hd
  · exact (h.restrictTo P).congr fun n x => (if_pos x.property).symm
  · exact (k.restrictTo _).congr fun n x => (if_neg x.property).symm

theorem probe {b : ∀ n, B n → Bool} (h : Gets S Q f) (k : ∀ n, b n ∈ Q n) :
    Cheap S (fun n x => b n (f n x)) :=
  Easy.probe h fun n => ⟨_,k n,rfl⟩

end Gets

def duo {X Y : Type} (s : Code X) (t : Code Y) : Code (X × Y) :=
  read Prod.fst s ∪ read Prod.snd t
def pair (Q : Ports B) (D : Ports C) : Ports (fun n => B n × C n) :=
  fun n => duo (Q n) (D n)

theorem Narrow.duo (h : Narrow Q) (k : Narrow D) : Narrow (Circuit.pair Q D) :=
  (h.pull fun n (x : B n × C n) => x.1).pair (k.pull fun n (x : B n × C n) => x.2)

theorem Gets.paired (h : Gets S Q f) (k : Gets S D v) :
    Gets S (pair Q D) (fun n x => (f n x,v n x)) := by
  simp only [Gets,pair,duo,read_union,read_comp]
  exact Easy.pair h k

theorem Gets.fst {u : ∀ n, A n → B n × C n} (h : Gets S (pair Q D) u) :
    Gets S Q (fun n x => (u n x).1) :=
  (Gets.by_wire (S:=pair Q D) (Q:=Q) (f:=fun _ => Prod.fst)
    (fun _ => Set.subset_union_left)).comp h

theorem Gets.snd {u : ∀ n, A n → B n × C n} (h : Gets S (pair Q D) u) :
    Gets S D (fun n x => (u n x).2) :=
  (Gets.by_wire (S:=pair Q D) (Q:=D) (f:=fun _ => Prod.snd)
    (fun _ => Set.subset_union_right)).comp h

def arr (J : ℕ → Type) (Q : Ports B) : Ports (fun n => J n → B n) :=
  fun n => ⋃ j, read (fun f => f j) (Q n)

theorem Narrow.arr [∀ n, Fintype (J n)] (h : Narrow Q)
    (hj : Poly (fun n => Fintype.card (J n))) : Narrow (Circuit.arr J Q) := by
  obtain ⟨c,hc,hw⟩ := h
  exact ⟨_,hj.mul hc,fun n => Width.many (fun _ => Width.pull _ (hw n))⟩

theorem Gets.item {u : ∀ n, A n → J n → B n} (h : Gets S (arr J Q) u) (j : ∀ n, J n) :
    Gets S Q (fun n x => u n x (j n)) :=
  (Gets.by_wire (S:=arr J Q) (Q:=Q) (f:=fun n u => u (j n))
    (fun n => Set.subset_iUnion (fun k => read (fun u : J n → B n => u k) (Q n)) (j n))).comp h

theorem Gets.array [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    {u : ∀ n, A n → J n → B n} (hj : Poly (fun n => Fintype.card (J n)))
    (h : ∀ j : ∀ n, J n, Gets S Q (fun n x => u n x (j n))) :
    Gets S (arr J Q) u := by
  have k := Easy.all (S:=S) (fun n j => read (fun x => u n x j) (Q n)) hj h
  apply k.out
  rintro n _ ⟨_,ha,rfl⟩
  obtain ⟨i,_,hy,rfl⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨i,_,hy,rfl⟩

theorem narrow_bit : Narrow (fun _ => single (@id Bool)) := Narrow.one _

theorem Cheap.get {b : ∀ n, A n → Bool} (h : Cheap S b) :
    Gets S (fun _ => single (@id Bool)) b := by
  simpa only [Gets,read_single,Function.id_comp] using (show Easy _ _ from h)

theorem Test.pull {P : ∀ n, A n → Prop} (π : ∀ n, B n → A n) (h : Test S P) :
    Test (fun n => read (π n) (S n)) (fun n y => P n (π n y)) := by
  simpa only [Test,Function.comp_def] using Cheap.pull π (show Cheap _ _ from h)

end SSEID.Circuit
end
