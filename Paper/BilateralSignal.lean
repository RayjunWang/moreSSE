import Paper.BilateralEdges

/-!
# Repeating a labelled closed walk in both directions
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n r d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n} {C : Mat r r}

/-- The source vertex and label at each time determine the path. -/
def observed (x : (edgeGraph A).X) (j : ℤ) : Fin m × ℕ :=
  ((x.val j).1,(x.val j).2.2.val)

theorem arc_ext {e f : Arcs A} (hs : e.1 = f.1) (ht : e.2.1 = f.2.1)
    (hl : e.2.2.val = f.2.2.val) : e = f := by
  obtain ⟨i,j,a⟩ := e
  obtain ⟨k,l,b⟩ := f
  change i = k at hs
  change j = l at ht
  subst k l
  exact congrArg (fun v => (⟨i,j,v⟩ : Arcs A)) (Fin.ext hl)

theorem observed_inj : Function.Injective (@observed m A) := by
  intro x y h
  apply Subtype.ext
  funext j
  apply arc_ext
  · exact congrArg Prod.fst (congrFun h j)
  · exact (x.property j).trans
      ((congrArg Prod.fst (congrFun h (j+1))).trans (y.property j).symm)
  · exact congrArg Prod.snd (congrFun h j)

def atPhase (x : Point d A) (i : Fin d) : Arcs A :=
  ⟨(x.val i).1,(x.val (i+1)).1,⟨(x.val i).2,x.property i⟩⟩

def periodicPath (x : Point d A) : (edgeGraph A).X :=
  ⟨fun j => atPhase x j,fun j => by
    change (x.val ((j : Fin d)+1)).1 = (x.val ((↑(j+1) : Fin d))).1
    rw [Int.cast_add,Int.cast_one]⟩

theorem observed_periodic (x : Point d A) (k : ℤ) :
    observed (periodicPath x) k = x.val k := rfl

theorem observed_phase (x : Point d A) (i : Fin d) :
    observed (periodicPath x) i.val = x.val i := by
  rw [observed_periodic,Int.cast_natCast,Fin.cast_val_eq_self]

theorem periodic_inj : Function.Injective (@periodicPath m d _ A) := by
  intro x y h
  apply Subtype.ext
  funext i
  rw [← observed_phase x,← observed_phase y,h]

theorem periodic_turn (x : Point d A) (t : ℤ) :
    periodicPath (turn x t) = shift (periodicPath x) t := by
  apply observed_inj
  funext k
  change x.val ((k : Fin d)+(t : Fin d)) = x.val (↑(t+k) : Fin d)
  rw [Int.cast_add,add_comm]

theorem periodic_fixed (x : Point d A) : shift (periodicPath x) d = periodicPath x := by
  rw [← periodic_turn,Int.cast_natCast,Fin.natCast_self,turn_zero]

end WilliamsSSE.Paper.Conjugacy
end
