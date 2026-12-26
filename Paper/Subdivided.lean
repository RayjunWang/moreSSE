import Paper.Preserved

/-! # Arbitrary nilpotent expansions preserve every visit to a retained vertex -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Action Williams.Subdivision Williams.Rounding Williams.Rounding.Hub
open Matrix Sum PowerSeries
variable {I J K L T W Λ Ψ : Type} {a b m n r N k d l : ℕ}
variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
local notation "M" => Matrix I I ℕ
variable {F G H : ℕ → Matrix I I ℕ} {E : Matrix I I ℕ}

variable (k : ℕ) (p : I → Λ) (c : Λ)
omit [DecidableEq J] in
theorem discardM_zero (A : M) (B : Matrix J I ℕ) :
    Preserved k (fromBlocks A 0 B (0 : Matrix J J ℕ)) A (first I J) 1 (paint p c J) p := by
  apply Preserved.step (vcat A B) (hcat (1:M) (0 : Matrix I J ℕ))
  · simp [vh]
  · simp [hv]
  · simp [first,hv]
  · rintro i (j|j) t
    · change 0 < (1 : M) i j at t
      by_cases e : i=j
      · subst j;rfl
      · simp [one_apply,e] at t
    · exact False.elim ((lt_irrefl 0) t)

/-- Delete a nilpotent component with no incoming edges. At each
stage remove all columns of the nilpotent block that are zero. -/
theorem discardM (A : M) (B : Matrix J I ℕ) (N : Matrix J J ℕ)
    (h : N^(n+1) = 0) : Preserved k (fromBlocks A 0 B N) A (first I J) 1 (paint p c J) p := by
  induction n generalizing B N with
  | zero =>
    rw [pow_one] at h
    rw [h]
    exact discardM_zero k p c _ _
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨P,b,c⟩ := cut_zero h
    have e (j : ℕ) : (P*N)^(j+1) = P*N^(j+1) := by
      induction j with
      | zero => simp
      | succ j ig =>
        rw [pow_succ',ig,← mul_assoc,mul_assoc P N P,b,mul_assoc,← pow_succ']
    have t : (P*N)^(n+1) = 0 := (e n).trans c
    apply Preserved.chain _ (ih (P*B) (P*N) t)
    apply Preserved.step (fromBlocks A 0 B N) (fromBlocks (1:M) 0 0 P)
    · simp [fromBlocks_multiply,b]
    · simp [fromBlocks_multiply]
    · simp [first,blocks_vcat]
    · rintro (i|i) (j|j) x
      · by_cases e : i=j
        · subst j;rfl
        · simp [one_apply,e] at x
      · simp at x
      · simp at x
      · rfl

theorem separateM (A : M) (C : Matrix I J ℕ) (B : Matrix J I ℕ) (N : Matrix J J ℕ) :
    Preserved k (fromBlocks A C B N) (fromBlocks (fromBlocks A (C*B) 1 0)
      (vcat (C*N) 0) (hcat 0 B) N) (first I J) (first (I ⊕ I) J * first I I)
      (paint p c J) (paint (paint p c I) c J) := by
  let R := fromBlocks (hcat (1:M) (0:M)) (0 : Matrix I J ℕ) (hcat (0 : Matrix J I ℕ) B) N
  let T := fromBlocks (vcat A (1:M)) (vcat C 0) (0 : Matrix J I ℕ) (1 : Matrix J J ℕ)
  apply Preserved.step' R T
  · simp [R,T,fromBlocks_multiply,hv]
  · unfold R T
    rw [fromBlocks_multiply,vh,vh,fromBlocks_add]
    simp [v_mul]
  · simp [R,blocks_vcat,first,hv,v_mul]
  · rintro (i|i) ((j|j)|j) t
    · change 0 < (1 : M) i j at t
      by_cases e : i=j
      · subst j;rfl
      · simp [one_apply,e] at t
    · exact False.elim ((lt_irrefl 0) t)
    · exact False.elim ((lt_irrefl 0) t)
    · exact False.elim ((lt_irrefl 0) t)
    · rfl
    · rfl

theorem compare_marks (m : ℕ) (A : M)
    (C : Matrix I J ℕ) (B : Matrix J I ℕ) (N : Matrix J J ℕ)
    (F : Matrix I K ℕ) (G : Matrix K I ℕ) (Z : Matrix K K ℕ)
    (hn : N^(n+1)=0) (hz : Z^(n+1)=0)
    (h : C*N^m=0) (g : F*Z^m=0)
    (e : ∀ n : ℕ, C*N^n*B = F*Z^n*G) :
    Preserved k (fromBlocks A C B N) (fromBlocks A F G Z) (first I J) (first I K)
      (paint p c J) (paint p c K) := by
  induction m generalizing I with
  | zero =>
    rw [pow_zero,Matrix.mul_one] at h g
    subst C F
    exact (discardM k p c A B N hn).chain (discardM k p c A G Z hz).rev
  | succ m ih =>
    have a := e 0
    simp only [pow_zero,Matrix.mul_one] at a
    apply (separateM k p c A C B N).chain
    apply Preserved.chain _ (separateM k p c A F G Z).rev
    rw [a]
    apply Preserved.inner _ (first I I)
    apply ih
    · rw [v_mul,Matrix.mul_assoc,← pow_succ',h,Matrix.zero_mul,v_zero]
    · rw [v_mul,Matrix.mul_assoc,← pow_succ',g,Matrix.zero_mul,v_zero]
    · intro n
      rw [v_mul,vh,v_mul,vh]
      simp only [Matrix.mul_zero,Matrix.zero_mul]
      rw [Matrix.mul_assoc C N,← pow_succ',Matrix.mul_assoc F Z,← pow_succ',e]

theorem match_marks (A A' : M)
    (C : Matrix I J ℕ) (B : Matrix J I ℕ) (N : Matrix J J ℕ)
    (F : Matrix I K ℕ) (G : Matrix K I ℕ) (Z : Matrix K K ℕ)
    (hn : Nil N) (hz : Nil Z) (e : seq A C B N = seq A' F G Z) :
    Preserved k (fromBlocks A C B N) (fromBlocks A' F G Z) (first I J) (first I K)
      (paint p c J) (paint p c K) := by
  have eq : A=A' := congrFun e 0
  subst A'
  obtain ⟨m,h⟩ := hn
  obtain ⟨n,g⟩ := hz
  have a : N^(m+n+1)=0 := by rw [pow_succ,pow_add,h,zero_mul,zero_mul]
  have b : Z^(m+n+1)=0 := by rw [pow_succ,pow_add,g,mul_zero,zero_mul]
  apply compare_marks k p c (m+n+1) _ _ _ _ _ _ _ a b
  · rw [a,Matrix.mul_zero]
  · rw [b,Matrix.mul_zero]
  · exact fun j => congrFun e (j+1)

theorem match_expansions (x y : Expansion F) :
    Preserved k x.graph y.graph (first I x.R) (first I y.R)
      (paint p c x.R) (paint p c y.R) :=
  match_marks k p c _ _ _ _ _ _ _ _ x.nil y.nil (x.seq_eq.trans y.seq_eq.symm)

end WilliamsSSE.Paper.Decoration
end
