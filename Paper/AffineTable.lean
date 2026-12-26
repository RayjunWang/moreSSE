import Paper.AffineNumbering
import Mathlib.Algebra.Group.MinimalAxioms

/-! # Certifying a finite group law on the indices of the output -/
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

abbrev Table := ℕ × List ℕ × List (List ℕ)

def neg (t : Table) (i : ℕ) := t.2.1.getD i 0

def plus (t : Table) (i j : ℕ) := (t.2.2.getD i []).getD j 0

def GroupLaw (K : ℕ) (t : Table) :=
  t.1<K ∧
  (∀ i < K, neg t i < K ∧ plus t t.1 i=i ∧ plus t (neg t i) i=t.1) ∧
  (∀ i < K, ∀ j < K, plus t i j<K ∧ plus t i j=plus t j i) ∧
  ∀ i < K, ∀ j < K, ∀ k < K, plus t (plus t i j) k=plus t i (plus t j k)

def Compatible (K : ℕ) (t : Table) (f : List ℕ) :=
  ∀ i < K, ∀ j < K, ∀ u < K, ∀ v < K, plus t i j = plus t u v →
    plus t (f.getD i 0) (f.getD j 0) = plus t (f.getD u 0) (f.getD v 0)

def Works (K : ℕ) (t : Table) (F : List (List ℕ)) :=
  GroupLaw K t ∧ ∀ f ∈ F, Compatible K t f

variable {t : Table}

@[implicit_reducible] def abelian (h : GroupLaw K t) : AddCommGroup (Fin K) := by
  let _ : Zero (Fin K) := ⟨⟨t.1,h.1⟩⟩
  let _ : Neg (Fin K) := ⟨fun i => ⟨neg t i,(h.2.1 _ i.isLt).1⟩⟩
  let _ : Add (Fin K) := ⟨fun i j => ⟨plus t i j,(h.2.2.1 _ i.isLt _ j.isLt).1⟩⟩
  let g : AddGroup (Fin K) := AddGroup.ofLeftAxioms
    (fun i j k => Fin.ext (h.2.2.2 _ i.isLt _ j.isLt _ k.isLt))
    (fun i => Fin.ext (h.2.1 _ i.isLt).2.1)
    (fun i => Fin.ext (h.2.1 _ i.isLt).2.2)
  exact {g with add_comm := fun i j => Fin.ext (h.2.2.1 _ i.isLt _ j.isLt).2}

theorem compatible_affine (h : GroupLaw K t) {p : Equiv.Perm (Fin K)}
    (f : Compatible K t (line p)) : @IsAffine (Fin K) (abelian h) p := by
  let _ := abelian h
  apply (affine_iff p).mpr
  intro i j u v e
  have q := f _ i.isLt _ j.isLt _ u.isLt _ v.isLt (congrArg Fin.val e)
  rw [read_line,read_line,read_line,read_line] at q
  exact Fin.ext q

end WilliamsSSE.Paper.AffineLabels
end
