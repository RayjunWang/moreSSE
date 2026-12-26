import Paper.BilateralLabelling
import Paper.BilateralSignal

/-!
# The same half-edge rule on finite cycles and bi-infinite paths
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m}

def slideCode (P : Mat m n) (Q : Mat n m) : Code (twoStep P Q) (twoStep Q P) :=
  ⟨⟨slide P Q,unslide P Q,cancel_slide P Q,slide_cancel P Q⟩,slide_shift P Q⟩

theorem slide_local (P : Mat m n) (Q : Mat n m) : (slideCode P Q).Reads 0 1 :=
  fun _ _ w => Subtype.ext (Prod.ext
    (congrArg (fun p : PairArc P Q => p.val.2) w.zero)
    (congrArg (fun p : PairArc P Q => p.val.1) (w (0+1) (by omega) (by omega))))

theorem unslide_local (P : Mat m n) (Q : Mat n m) : (slideCode P Q).inv.Reads 1 0 :=
  fun _ _ w => Subtype.ext (Prod.ext
    (congrArg (fun p : PairArc Q P => p.val.2) (w (0-1) (by omega) (by omega)))
    (congrArg (fun p : PairArc Q P => p.val.1) w.zero))

def pivotCode (p : Packing A P Q) (q : Packing B Q P) :
    Code (edgeGraph A) (edgeGraph B) :=
  ((halvesCode p).comp (slideCode P Q)).comp (halvesCode q).inv

theorem pivot_local (p : Packing A P Q) (q : Packing B Q P) :
    (pivotCode p q).Reads 0 1 :=
  ((halves_local p).compose (slide_local P Q)).compose (assemble_local q)

theorem unpivot_local (p : Packing A P Q) (q : Packing B Q P) :
    (pivotCode p q).inv.Reads 1 0 :=
  (halves_local q).compose ((unslide_local P Q).compose (assemble_local p))

def halfPair (e : WilliamsSSE.Patterns.Edge P Q) : PairArc P Q :=
  ⟨(⟨e.src,e.mid,⟨e.a,e.ha⟩⟩,⟨e.mid,e.dst,⟨e.b,e.hb⟩⟩),rfl⟩

theorem halves_at (p : Packing A P Q) (x : Point d A) (k : ℤ) :
    ((halvesCode p).e (periodicPath x)).val k = halfPair (p.read x k) := rfl

theorem pivot_periodic (p : Packing A P Q) (q : Packing B Q P) (x : Point d A) :
    (pivotCode p q).e (periodicPath x) = periodicPath (p.pivot q x) := by
  apply (halvesCode q).e.injective
  change (halvesCode q).e ((halvesCode q).e.symm
    (slide P Q ((halvesCode p).e (periodicPath x)))) = _
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  funext k
  rw [halves_at,p.pivot_read]
  apply Subtype.ext
  change ((((halvesCode p).e (periodicPath x)).val k).val.2,
    (((halvesCode p).e (periodicPath x)).val (k+1)).val.1) = _
  rw [halves_at,halves_at,Int.cast_add,Int.cast_one]
  rfl

end WilliamsSSE.Paper.Conjugacy
end
