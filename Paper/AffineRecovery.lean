import Paper.AffineEncoding

/-! # Simultaneous affine coordinates for the entire finite group -/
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

theorem encoded_compatible (e : Fin K ≃ G) (p : Equiv.Perm (Fin K))
    (h : ∀ i j u v, e i + e j = e u + e v → e (p i) + e (p j) = e (p u) + e (p v)) :
    Compatible K (encodeGroup e) (line p) := by
  intro i hi j hj u hu v hv
  let a : Fin K := ⟨i,hi⟩
  let b : Fin K := ⟨j,hj⟩
  let c : Fin K := ⟨u,hu⟩
  let d : Fin K := ⟨v,hv⟩
  rw [read_plus e a b,read_plus e c d,read_line p a,read_line p b,read_line p c,
    read_line p d,read_plus,read_plus]
  intro z
  rw [h a b c d (e.symm.injective (Fin.ext z))]

theorem works {A : Mat m m} (r : Recurrent A) (a : Classifier A (Fin K)) (f : SelfAction.full a F) :
    ∃ t, Works K t F := by
  let e := identify a (canonical r).c
  refine ⟨encodeGroup e,encoded e,?_⟩
  intro l h
  obtain ⟨p,u,rfl⟩ := (f l).mp h
  exact encoded_compatible e p (affine_in_labels a r u)

theorem recover {a : Code} {w : Report} (h : SelfAction.Correct a w) :
    ∃ t, Works w.2.1 t w.2.2.2 := by
  obtain ⟨_,r,s,f⟩ := h
  exact works r (SelfAction.numbered s r) f

end WilliamsSSE.Paper.AffineLabels
end
