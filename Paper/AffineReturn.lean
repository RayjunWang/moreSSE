import Paper.AffineCells

/-! # Transporting the additive coordinates of a primitive return -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}

def fromReturn (c : Phases g A p) (a : Labels (returnAt g A p)) : Labels A := by
  let pay (x : Mark A) := a.c.pay (atPhase c x)
  have test (x y : Mark A) : Same x y ↔ pay x = pay y :=
    (phase_test c x y).trans (a.c.test _ _)
  let u := (return_count c (exact_count a.c)).some
  let e := Finite.equivFin a.G
  choose r h using u.onto
  have inj (i j : a.G) (b : Same (r (e i)) (r (e j))) : i=j :=
    e.injective ((h _).symm.trans (((u.test _ _).mp b).trans (h _)))
  exact ⟨a.G,⟨pay,test,enough pay test (fun i => r (e i)) inj⟩⟩

def returnLabels (c : Phases g A p) (a : PrimitiveGraph (returnAt g A p))
    (e : Fintype.card I ≤ K) :=
  fromReturn c (primitive a ((Colours.size g 0).trans e))

theorem aligned_return (c : Phases g A p) (a : PrimitiveGraph (returnAt g A p))
    (e : Fintype.card I ≤ K) (rb : Recurrent B) (s : Lag A B U V k)
    (b : Phases h B p) (t : PrimitiveGraph (returnAt h B p))
    (f : Fintype.card J ≤ K) (w : Aligned g h U) :
    Preserves (returnLabels c a e) (returnLabels b t f) s := by
  have z := s.phase_name rb w
  subst h
  let r := (atPhase c (tagged rb s)).lag
  let d := primitive a ((Colours.size g 0).trans e)
  intro x y u v q
  have l := primitive_preserves a ((Colours.size g 0).trans e) t
    ((Colours.size (advance g U) 0).trans f) r (atPhase b x) (atPhase b y)
      (atPhase b u) (atPhase b v) q
  exact (replace d (phase_pre c rb s b x) (phase_pre c rb s b y)
    (phase_pre c rb s b u) (phase_pre c rb s b v)).mpr l

end WilliamsSSE.Paper.AffineLabels
end
