import Paper.Observed

/-! # Tracking columns and vertex colours simultaneously -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Action Williams.Subdivision Williams.Rounding Williams.Rounding.Hub
open Matrix PowerSeries
variable {I J K L T W Y Λ Ψ : Type} {a b m n r N k d : ℕ}
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {F : Matrix T T ℕ}
  {C : Matrix I K ℕ} {D : Matrix J L ℕ} {G : Matrix T W ℕ}
  {U : Matrix L K S} {V : Matrix W L S}
  {p : I → Λ} {q : J → Λ} {t : T → Λ}

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype T] [Fintype W]
variable [DecidableEq J]

def Tracked (N : ℕ) (A : Matrix I I ℕ) (B : Matrix J J ℕ)
    (C : Matrix I K ℕ) (D : Matrix J L ℕ) (U : Matrix L K S) (p : I → Λ) (q : J → Λ) : Prop :=
  FiniteM U ∧ ∀ {m n : ℕ} (e : Fin m ≃ I) (f : Fin n ≃ J),
    ∃ (a : ℕ) (P : Matrix J I ℕ) (u : Periods.Moves (number B f) (number A e)),
      Actual B A f e a P u ∧ Observes N q p f e u ∧
      Modulo B ((X : S)^a • constM (P*C)) (constM D*U)

omit [Fintype K] in
theorem Tracked.forget (h : Tracked N A B C D U p q) : Tracks A B C D U := by
  obtain ⟨a,P,_,w,_,t⟩ := h.2 (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  exact ⟨h.1,a,P,w.word,t⟩

omit [Fintype K] in
theorem Tracked.join [DecidableEq T] (h : Tracked N A B C D U p q)
    (g : Tracked N B F D G V q t) : Tracked N A F C G (V*U) p t := by
  refine ⟨g.1.mul h.1,?_⟩
  intro m n e f
  let j := (Fintype.equivFin J).symm
  obtain ⟨d,P,_,w,c,x⟩ := h.2 e j
  obtain ⟨l,Q,_,z,b,y⟩ := g.2 j f
  refine ⟨l+d,Q*P,_,z.join w,b.join c,?_⟩
  have a := (x.along z.word).shift l
  have u := y.right h.1
  rw [Matrix.mul_smul,smul_smul,← pow_add,← constM_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← constM_mul] at a
  rw [Matrix.smul_mul,Matrix.mul_assoc] at u
  exact a.trans u

omit [Fintype K] in
theorem Tracked.map (h : Tracked N A B C D U p q) (z : Λ → Ψ) :
    Tracked N A B C D U (z ∘ p) (z ∘ q) := by
  refine ⟨h.1,?_⟩
  intro m n e f
  obtain ⟨a,P,u,w,c,x⟩ := h.2 e f
  exact ⟨a,P,u,w,c.map z,x⟩

theorem Tracked.restrict {M R : Type} [Fintype R] (h : Tracked N A B C D U p q)
    (T : Matrix K M ℕ) (Q : Matrix L R ℕ) (Z : Matrix R M S)
    (l : FiniteM Z) (e : U*constM T=constM Q*Z) :
    Tracked N A B (C*T) (D*Q) Z p q := by
  refine ⟨l,?_⟩
  intro m n j f
  obtain ⟨a,P,u,w,c,x⟩ := h.2 j f
  refine ⟨a,P,u,w,c,?_⟩
  have b := x.right (finite_const T)
  rw [Matrix.smul_mul,← constM_mul,Matrix.mul_assoc,Matrix.mul_assoc,e,
    ← Matrix.mul_assoc (constM D),← constM_mul] at b
  exact b

theorem Tracked.back [DecidableEq I] [DecidableEq L]
    (h : Tracked N A B C D U p q) {H : Matrix K L S} (r : FiniteM H)
    (inv : U*H=1) : Tracked N B A D C H q p := by
  refine ⟨r,?_⟩
  intro m n j f
  obtain ⟨d,P,u,w,c,x⟩ := h.2 f j
  obtain ⟨a,Q,g,e⟩ := w.back
  refine ⟨a,A^d*Q,_,g,c.back,?_⟩
  have b := ((x.right r).along g.word).shift a
  rw [Matrix.mul_assoc,inv,Matrix.mul_one,← constM_mul (A^d*Q) D] at b
  apply b.symm.trans
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_add,add_comm a d,
    ← Matrix.mul_assoc,← constM_mul,Matrix.mul_assoc (A^d),← Matrix.mul_assoc Q,e,
    ← Matrix.mul_assoc,← pow_add,constM_mul,Matrix.mul_assoc]
  exact (Modulo.time A ((finite_const C).mul r) _).symm

end WilliamsSSE.Paper.Decoration
end
