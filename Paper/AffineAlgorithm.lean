import Paper.AffineCheck

/-! # Computing a permutation table together with common affine coordinates -/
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
variable {G : Type} [AddCommGroup G] {F : List (List ℕ)}
open SelfAction (line read_line Report)
open Primrec
variable {α : Type} [Primcodable α] {a u v : α → ℕ} {t : α → Table}
    {f : α → List ℕ} {w : α → List (List ℕ)}

theorem works_semi (ha : Primrec a) (ht : Primrec t) (hw : Primrec w) :
    Semi (fun x => Works (a x) (t x) (w x)) := by
  unfold Works
  refine (Semi.of_prim (law_prim ha ht)).and ?_
  apply Semi.listAll hw
  exact Semi.of_prim (compatible_prim (ha.comp fst) (ht.comp fst) snd)

def Certificate (a : Code) (p : Report × Table) :=
  SelfAction.Cert a p.1 ∧ Works p.1.2.1 p.2 p.1.2.2.2

theorem cert_semi : Semi (fun x : Code × Report × Table => Certificate x.1 x.2) := by
  have e : Primrec (fun x : Code × Report × Table => x.2.1.2) := snd.comp (fst.comp snd)
  exact (SelfAction.cert_semi.comp (pair fst (fst.comp snd))).and
    (works_semi (fst.comp e) (snd.comp snd) (snd.comp (snd.comp e)))

theorem exists_cert (a : Code) : ∃ p, Certificate a p := by
  obtain ⟨w,h⟩ := SelfAction.exists_cert a
  obtain ⟨t,g⟩ := recover (SelfAction.correct h)
  exact ⟨(w,t),h,g⟩

def Solution (a : Code) (w : Report) (t : Table) :=
  SSE (decode a) (decode w.1) ∧
  (∃ (r : Recurrent (decode w.1).2) (s : Listing.Roster (decode w.1).2 w.2.1 w.2.2.1)
    (h : GroupLaw w.2.1 t), SelfAction.full (SelfAction.numbered s r) w.2.2.2 ∧
      ∀ p ∈ (SelfAction.numbered s r).actionGroup, @IsAffine _ (abelian h) p) ∧
  ∃ S : Setoid (Fin w.2.1), (∀ i j, S.r i j ↔ SelfAction.Orbit w.2.2.2 i j) ∧
    Nat.card (Quotient S) = Nat.card (Partners.Classes (decode a))

theorem solution {x : Code} {p : Report × Table} (h : Certificate x p) :
    Solution x p.1 p.2 := by
  obtain ⟨c,l,b⟩ := h
  have y := SelfAction.correct c
  refine ⟨y.1,?_,SelfAction.orbit_count y⟩
  obtain ⟨r,s,t⟩ := y.2
  exact ⟨r,s,l,t,fun f h => compatible_affine l (b _ ((t _).mpr ⟨f,h,rfl⟩))⟩

theorem affine_table :
    ∃ f : Code → Report × Table, Computable f ∧ ∀ a, Solution a (f a).1 (f a).2 := by
  obtain ⟨f,u,h⟩ := Listing.select (R:=Certificate) cert_semi exists_cert
  exact ⟨f,u,fun _ => solution (h _)⟩

end WilliamsSSE.Paper.AffineLabels
end
