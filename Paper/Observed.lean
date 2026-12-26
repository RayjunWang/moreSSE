import Paper.Delayed

/-!
# Observations on a short periodic point

Graph vertices can have arbitrary finite index types. We require the
construction to work for every numbering of the two ends. The observer
can record selected vertex occurrences with their time positions.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams WilliamsSSE.Periods Matrix
variable {I J K L T X Y : Type} {a b m n r d N : ℕ} [NeZero d]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {P : Matrix I J ℕ} {Q : Matrix J I ℕ} {R : Matrix J K ℕ}
  {e : Fin m ≃ I} {f : Fin n ≃ J} {g : Fin r ≃ K}

abbrev number (A : Matrix I I ℕ) (e : Fin m ≃ I) := A.submatrix e e

def site (e : Fin m ≃ I) (x : Point d (number A e)) (i : Fin d) : I := e (x.val i).1

def Observes (N : ℕ) (p : I → X) (q : J → X) (e : Fin m ≃ I) (f : Fin n ≃ J)
    (u : Moves (number A e) (number B f)) : Prop :=
  ∀ (d : ℕ) [NeZero d], d ≤ N → ∀ (x : Point d (number A e)) (i : Fin d),
    p (site e x i) = q (site f ((u d).functor x) i)

variable {p : I → X} {q : J → X} {s : K → X}
  {u : Moves (number A e) (number B f)} {v : Moves (number B f) (number C g)}

theorem Observes.join (h : Observes N p q e f u) (t : Observes N q s f g v) :
    Observes N p s e g (thenMove u v) :=
  fun d _ hd x i => (h d hd x i).trans (t d hd _ i)

theorem Observes.back (h : Observes N p q e f u) : Observes N q p f e (inverse u) := by
  intro d _ hd y i
  have w := h d hd ((u d).functor.symm y) i
  rw [Equiv.apply_symm_apply] at w
  exact w.symm

theorem Observes.map (h : Observes N p q e f u) (z : X → Y) :
    Observes N (z ∘ p) (z ∘ q) e f u := fun d _ hd x i => congrArg z (h d hd x i)

def Actual (A : Matrix I I ℕ) (B : Matrix J J ℕ) (e : Fin m ≃ I) (f : Fin n ≃ J)
    (a : ℕ) (P : Matrix I J ℕ) (u : Moves (number A e) (number B f)) :=
  Delayed (number A e) (number B f) a (P.submatrix e f) u

theorem unnumber {A : Matrix I J ℕ} (e : Fin m ≃ I) (f : Fin n ≃ J) :
    (A.submatrix e f).submatrix e.symm f.symm = A := by
  ext i j
  simp only [submatrix_apply,Equiv.apply_symm_apply]

theorem renumber {A : Matrix (Fin m) (Fin n) ℕ} (e : Fin m ≃ I) (f : Fin n ≃ J) :
    (A.submatrix e.symm f.symm).submatrix e f = A := by
  ext i j
  simp only [submatrix_apply,Equiv.symm_apply_apply]

theorem Actual.word [Fintype I] [Fintype J] (h : Actual A B e f a P u) :
    Action.Word A B P := by
  have z := Components.word_equiv (Delayed.word h) e.symm f.symm
  rwa [number,number,unnumber,unnumber,unnumber] at z

theorem Actual.join [Fintype J] (h : Actual A B e f a P u) (l : Actual B C f g b R v) :
    Actual A C e g (a+b) (P*R) (thenMove u v) := by
  unfold Actual
  rw [← submatrix_mul_equiv P R e f g]
  exact Delayed.join h l

theorem Actual.back [Fintype I] [Fintype J] [DecidableEq J] (h : Actual A B e f a P u) :
    ∃ (b : ℕ) (Q : Matrix J I ℕ), Actual B A f e b (B^a * Q) (inverse u) ∧ Q*P = B^b := by
  obtain ⟨b,T,w,t⟩ := Delayed.back h
  refine ⟨b,T.submatrix f.symm e.symm,?_,?_⟩
  · unfold Actual
    rw [← submatrix_mul_equiv _ _ f f e,renumber,Components.reindex_pow]
    exact w
  have eq := congrArg (fun Z => Z.submatrix f.symm f.symm) t
  dsimp only [number] at eq
  rw [← Components.reindex_pow,unnumber,← submatrix_mul_equiv _ _ f.symm e.symm f.symm,
    unnumber] at eq
  exact eq

theorem Actual.step [Fintype I] [Fintype J] (ha : P*Q = A) (hb : Q*P = B)
    (e : Fin m ≃ I) (f : Fin n ≃ J) :
    ∃ u, Actual A B e f 0 P u ∧
      ∀ (d : ℕ) [NeZero d] (x : Point d (number A e)) (i : Fin d),
      0 < P (site e x i) (site f ((u d).functor x) i) ∧
      0 < Q (site f ((u d).functor x) i) (site e x (i+1)) := by
  let l : Packing (number A e) (P.submatrix e f) (Q.submatrix f e) :=
    packed (by rw [submatrix_mul_equiv,ha])
  let w : Packing (number B f) (Q.submatrix f e) (P.submatrix e f) :=
    packed (by rw [submatrix_mul_equiv,hb])
  exact ⟨_,(Raw.step l w).delayed,fun _ _ x i => transport l w x i⟩

end WilliamsSSE.Paper.Decoration
end
