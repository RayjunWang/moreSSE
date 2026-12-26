import Paper.Schedule

/-!
# Encodings of the algebraic objects in one exchange
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Codec Protocol
open scoped Classical

def grid (d w : ℕ → ℕ) := arr (fun n => Fin (d n)) (arr (fun n => Fin (d n)) (num w))
def square (p : ℕ → Params) := grid (fun n => (p n).d) (fun n => (p n).b)
def pub (p : ℕ → Params) : Ports (fun n => Public (p n)) := pair (square p) (square p)
def factors (p : ℕ → Params) (w : ℕ → ℕ) : Ports (fun n => Factors (p n).d (p n).h) :=
  arr (fun n => Fin ((p n).h+1)) (arr (fun _ => Bool) (grid (fun n => (p n).d) w))

def share (p : ℕ → Params) : Ports (fun n => Share (p n)) :=
  arr (fun n => Idx (p n).d (p n).b (p n).h) (rz (fun n => (p n).w))
def mask (p : ℕ → Params) : Ports (fun n => Mask (p n)) :=
  arr (fun n => Gate (p n).d (p n).b (p n).h) (rz (fun n => (p n).w))
def view (p : ℕ → Params) : Ports (fun n => View (p n)) := pair (share p) (mask p)

variable {p : ℕ → Params} {J A B : ℕ → Type} {S : Ports A} {Q : Ports B}
variable {w d : ℕ → ℕ}

theorem narrow_grid (hd : Poly d) (hw : Poly w) : Narrow (grid d w) :=
  ((narrow_num hw).arr (poly_fin hd)).arr (poly_fin hd)

namespace Scale
variable (hp : Scale p)
include hp
theorem narrow_square : Narrow (square p) := narrow_grid hp.d hp.b
theorem narrow_pub : Narrow (pub p) := hp.narrow_square.duo hp.narrow_square
theorem narrow_factors (hw : Poly w) : Narrow (factors p w) :=
  ((narrow_grid hp.d hw).arr (poly_const (Fintype.card Bool))).arr
    (poly_fin (hp.h.add (poly_const 1)))
theorem narrow_share : Narrow (share p) := (narrow_rz hp.w).arr hp.index
theorem narrow_mask : Narrow (mask p) := (narrow_rz hp.w).arr hp.gate
theorem narrow_view : Narrow (Circuit.view p) := hp.narrow_share.duo hp.narrow_mask
end Scale

theorem Gets.four {a b c d f : ∀ n, A n → B n}
    (ha : Gets S Q a) (hb : Gets S Q b) (hc : Gets S Q c) (hd : Gets S Q d)
    (h : ∀ n, f n = a n ∨ f n = b n ∨ f n = c n ∨ f n = d n) :
    Gets S Q f := by
  apply (Easy.pair ha (Easy.pair hb (Easy.pair hc hd))).out
  intro n y hy
  rcases h n with he|he|he|he <;> rw [he] at hy
  · exact .inl hy
  · exact .inr (.inl hy)
  · exact .inr (.inr (.inl hy))
  · exact .inr (.inr (.inr hy))

section
variable [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
variable {f g : ∀ n, A n → J n → ZMod (2^(w n))}

theorem Gets.plus (hw : Poly w) (hj : Poly fun n => Fintype.card (J n))
    (h : Gets S (arr J (rz w)) f) (k : Gets S (arr J (rz w)) g) :
    Gets S (arr J (rz w)) (fun n x => f n x + g n x) :=
  array hj fun j => radd hw (h.item j) (k.item j)

theorem Gets.minus (hw : Poly w) (hj : Poly fun n => Fintype.card (J n))
    (h : Gets S (arr J (rz w)) f) (k : Gets S (arr J (rz w)) g) :
    Gets S (arr J (rz w)) (fun n x => f n x - g n x) :=
  array hj fun j => rsub hw (h.item j) (k.item j)

theorem Gets.same (hw : Poly w) (hj : Poly fun n => Fintype.card (J n))
    (h : Gets S (arr J (rz w)) f) (k : Gets S (arr J (rz w)) g) :
    Test S (fun n x => f n x = g n x) :=
  equal hj (req hw) h k
end

theorem Gets.entryAt {f : ∀ n, A n → Mat (d n)} (hf : Gets S (grid d w) f)
    (i j : ∀ n, Fin (d n)) :
    Gets S (num w) (fun n x => f n x (i n) (j n)) :=
  (hf.item i).item j

theorem Gets.gridOf (hd : Poly d) [∀ n, Nonempty (Fin (d n))]
    {f : ∀ n, A n → Mat (d n)}
    (h : ∀ i j : ∀ n, Fin (d n), Gets S (num w) (fun n x => f n x (i n) (j n))) :
    Gets S (grid d w) f :=
  array (poly_fin hd) fun i => array (poly_fin hd) (h i)

end SSEID.Circuit
end
