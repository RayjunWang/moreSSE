import Paper.Tables

/-!
# Boolean circuits for the quadratic residual map
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Codec Protocol
open scoped Classical

namespace At
variable (p : Params)
def ix : Gate p.d p.b p.h → Idx p.d p.b p.h
  | .bit i => i
  | _ => (0,false,0,0,0)
def row : Gate p.d p.b p.h → Fin p.d
  | .bit _ => 0
  | .start i _ | .mid _ i _ | .stop i _ => i
def col : Gate p.d p.b p.h → Fin p.d
  | .bit _ => 0
  | .start _ j | .mid _ _ j | .stop _ j => j
def step : Gate p.d p.b p.h → Fin p.h
  | .mid m _ _ => m
  | _ => 0
end At

variable {p : ℕ → Params} {A : ℕ → Type} {S : Ports A}
variable {f : ∀ n, A n → Share (p n)} {P : ∀ n, A n → Public (p n)}
variable (hp : Scale p)
include hp

theorem Gets.cellAt (hf : Gets S (share p) f)
    (m : ∀ n, Fin ((p n).h+1)) (s : ℕ → Bool) (i j : ∀ n, Fin (p n).d) :
    Gets S (rz (fun n => (p n).w)) (fun n x => cell (f n x) (m n) (s n) (i n) (j n)) := by
  unfold cell decode
  apply rsum hp.w (poly_fin hp.b)
  intro k
  exact rmul hp.w (fixed _) (hf.item (fun n => (m n,s n,i n,j n,k n)))

theorem Gets.productAt (hf : Gets S (share p) f)
    (m : ∀ n, Fin ((p n).h+1)) (s : ℕ → Bool) (i j : ∀ n, Fin (p n).d) :
    Gets S (rz (fun n => (p n).w)) (fun n x => entry (f n x) (m n) (s n) (i n) (j n)) := by
  unfold entry
  apply rsum hp.w (poly_fin hp.d)
  intro k
  exact rmul hp.w (hf.cellAt hp m s i k) (hf.cellAt hp m (fun n => !(s n)) k j)

theorem Gets.residualAt (hf : Gets S (share p) f)
    (hP : Gets S (pub p) P) (hfmt : ∀ n x, format (p n) (P n x))
    (g : ∀ n, Gate (p n).d (p n).b (p n).h) :
    Gets S (rz (fun n => (p n).w)) (fun n x => residual (P n x).1 (P n x).2 (g n) (f n x)) := by
  let i := fun n => At.row (p n) (g n)
  let j := fun n => At.col (p n) (g n)
  let m := fun n => At.step (p n) (g n)
  have hx := hf.item (fun n => At.ix (p n) (g n))
  have ha := ((hP.fst.entryAt i j).nresize hp.w
    (fun n x => (hfmt n x).1 (i n) (j n))).ofNatR
  have hb := ((hP.snd.entryAt i j).nresize hp.w
    (fun n x => (hfmt n x).2 (i n) (j n))).ofNatR
  apply four ((hx.rmul hp.w hx).rsub hp.w hx)
    ((hf.productAt hp (fun _ => 0) (fun _ => false) i j).rsub hp.w ha)
    ((hf.productAt hp (fun n => (m n).castSucc) (fun _ => true) i j).rsub hp.w
      (hf.productAt hp (fun n => (m n).succ) (fun _ => false) i j))
    ((hf.productAt hp (fun n => Fin.last (p n).h) (fun _ => true) i j).rsub hp.w hb)
  intro n
  dsimp only [i,j,m]
  cases g n with
  | bit _ => exact .inl rfl
  | start _ _ => exact .inr (.inl rfl)
  | mid _ _ _ => exact .inr (.inr (.inl rfl))
  | stop _ _ => exact .inr (.inr (.inr rfl))

theorem Gets.quadratic (hf : Gets S (share p) f)
    (hP : Gets S (pub p) P) (hfmt : ∀ n x, format (p n) (P n x)) :
    Gets S (mask p) (fun n x => F (p n) (P n x) (f n x)) :=
  array hp.gate fun g => hf.residualAt hp hP hfmt g

theorem Gets.decoded {v : ℕ → ℕ} (hv : Poly v) (hf : Gets S (share p) f) :
    Gets S (factors p v) (fun n x => readFactors (f n x)) := by
  apply array (poly_fin (hp.h.add (poly_const 1)))
  intro m
  apply array (poly_const (Fintype.card Bool))
  intro s
  apply gridOf hp.d
  intro i j
  unfold readFactors decode
  apply nsum hv (poly_fin hp.b)
  intro k
  have hx := hf.item (fun n => (m n,s n,i n,j n,k n))
  exact nmul hv (fixed _) (hx.rval.nresize hv (fun _ _ => ZMod.val_lt _))

end SSEID.Circuit
end
