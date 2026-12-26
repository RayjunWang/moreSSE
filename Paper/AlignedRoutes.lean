import Paper.SplitColors

/-! # Aligned row and column routes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Action Williams.Subdivision Williams.Rounding Williams.Rounding.Hub
open Matrix Sum PowerSeries
variable {I J K L T W Λ Ψ : Type} {a b m n r N k d l : ℕ}
variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
local notation "M" => Matrix I I ℕ
variable {F G H : ℕ → Matrix I I ℕ} {E : Matrix I I ℕ}

variable {o : I → Λ} {blank : Λ}
theorem split_action (A : M) (C : Matrix I J ℕ) (B G : Matrix J I ℕ) (N : Matrix J J ℕ)
    (e : E*E=0) (h : Nil N) (p : ∀ n : ℕ, pulse E a (n+1) = C*N^n*G)
    (safe : k ≤ a ∨ ∀ i j, E i j ≠ 0 → o j = blank) :
    let D := pulse E a 0
    let P := fromBlocks (A+D) C (B+G) N
    let Q := fromBlocks A (hcat D C) (vcat A B) (fromBlocks D C G N)
    Tracked k P Q (first I J) (first I (I ⊕ J)) (move E a)
      (paint o blank J) (paint o blank (I ⊕ J)) ∧
    Preserved k Pᵀ Qᵀ (first I J) (first I (I ⊕ J))
      (paint o blank J) (paint o blank (I ⊕ J)) := by
  intro D P Q
  let R := fromBlocks A (hcat D C) B (hcat G N)
  let T := fromBlocks (1:M) (0 : Matrix I J ℕ)
    (vcat (1:M) (0 : Matrix J I ℕ)) (vcat (0 : Matrix I J ℕ) (1 : Matrix J J ℕ))
  have b : R*T=P := by simp [R,T,P,fromBlocks_multiply,hv]
  have c : T*R=Q := by
    unfold R T Q
    rw [fromBlocks_multiply,vh,vh,fromBlocks_add,v_mul,v_mul,v_add]
    simp
  have colors := split_colors A C B G N e h p safe
  constructor
  · refine Tracked.step R T b c (finite_move _ _) ?_
      (fun d _ hd i j y _ v => colors d hd i j y v)
    let L := fromBlocks D C G N
    obtain ⟨m,n⟩ := show Nil L from split_nil e C G N h p
    have j : ∀ u : ℕ, hcat D C * L^u * first I J = pulse E a u := by
      intro u
      unfold D L
      dsimp only [D]
      rw [split_row e C G N p,first,hv,Matrix.mul_zero,Matrix.mul_one,add_zero]
    have w := internal_pulse A (hcat D C) (vcat A B) L (first I J)
      (m := m) (by rw [n,Matrix.zero_mul]) j
    have r := (Modulo.refl Q (constM (first I (I ⊕ J)))).plus w
    rw [← constM_add] at r
    have g : T*first I J=first I (I ⊕ J)+vcat (0:M) (first I J) := by
      simp [T,first,blocks_vcat,v_add]
    rw [g,move,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,
      ← constM_mul,first_mul]
    exact r
  · apply Preserved.rev
    apply Tracked.step Rᵀ Tᵀ
    · rw [← transpose_mul,c]
    · rw [← transpose_mul,b]
    · exact FiniteM.one
    · apply Modulo.of_eq
      simp [T,first,fromBlocks_transpose,blocks_vcat]
    · intro d _ hd i j _ y v
      rw [← transpose_pow,transpose_apply] at y
      exact (colors d hd j i y v).symm

def ProtectedRoute (k : ℕ) (o : I → Λ) (blank : Λ) (F G : ℕ → M) (U : Matrix I I S) :=
  Anchored k o blank F G 1 U ∧ Anchored k o blank (Subdivision.flip F) (Subdivision.flip G) (1 : M) 1

theorem split_routed {E : M} (e : E*E=0)
    (C : Matrix I J ℕ) (B G : Matrix J I ℕ) (N : Matrix J J ℕ) (A : M) (h : Nil N)
    (p : ∀ n : ℕ, pulse E a (n+1) = C*N^n*G)
    (safe : k ≤ a ∨ ∀ i j, E i j ≠ 0 → o j = blank) :
    ProtectedRoute k o blank (fun n => seq A C B N n + pulse E a n) (reroute a E (seq A C B N)) (move E a) := by
  let x : Expansion (fun n => seq A C B N n + pulse E a n) :=
    { R := J, C := C, B := B+G, N := N, nil := h
      coeff := fun n => by rw [seq,p,Matrix.mul_add] }
  let y : Expansion (reroute a E (seq A C B N)) :=
    { R := I ⊕ J
      C := hcat (pulse E a 0) C, B := vcat A B, N := fromBlocks (pulse E a 0) C G N
      nil := split_nil e C G N h p
      coeff := fun n => (congrFun (sequence_step e C B G N A p) (n+1)).symm }
  have q : reroute a E (seq A C B N) 0 = A := by simp [reroute,seq]
  constructor
  · apply Anchored.full x y
    rw [Expansion.graph,Expansion.graph,q]
    exact (split_action A C B G N e h p safe).1
  · apply Anchored.full x.dual y.dual
    rw [Expansion.dual_graph,Expansion.dual_graph,Expansion.graph,Expansion.graph,q]
    exact (split_action A C B G N e h p safe).2

theorem route_action (h : FiniteList F) {E : M} (e : E*E=0) (a : ℕ)
    (safe : k ≤ a ∨ ∀ i j, E i j ≠ 0 → o j = blank) :
    ProtectedRoute k o blank (fun n => F n + pulse E a n) (reroute a E F) (move E a) := by
  have g : FiniteList (fun n => hcat (F n) (pulse E a n)) := by
    obtain ⟨m,t⟩ := h
    exact ⟨m+a+1,fun i hi => by dsimp only; rw [t _ (by omega),pulse,if_neg (by omega),h_zero]⟩
  obtain ⟨x⟩ := expand g
  obtain ⟨B,G,b⟩ := decomp x.B
  have q (n : ℕ) : F (n+1) = x.C*x.N^n*B ∧ pulse E a (n+1) = x.C*x.N^n*G := by
    have u := x.coeff n
    rw [b,mul_h] at u
    exact h_inj u
  have t : seq (F 0) x.C B x.N = F := by
    funext n
    cases n with
    | zero => rfl
    | succ n => exact (q n).1.symm
  have p := split_routed (a := a) e x.C B G x.N (F 0) x.nil (fun n => (q n).2) safe
  rwa [t] at p

variable {A : Matrix I I S} {i j : I}

theorem code_action (p : Valid A) (ne : i ≠ j) (hl : 0 < l)
    (e : 1 ≤ coeff l ((1-A) i j)) (safe : k < l ∨ o j = blank) :
    ProtectedRoute k o blank (code A) (code (transvection i j (X^l : S)*A)) (transvection i j (X^l : S)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hl)
  have z : (single i j 1 : M)*single i j 1 = 0 :=
    single_mul_single_of_ne _ _ _ _ (Ne.symm ne) _
  rw [split_coeff p e,routed_coeff p ne e,← move_single]
  apply route_action (read_finite (left_good p e)) z a
  rcases safe with h|h
  · exact .inl (by omega)
  · right
    intro u v g
    by_cases eq : j = v
    · exact eq ▸ h
    · simp [eq] at g

theorem choose_marks {P Q : Matrix I I S} {U : Matrix I I S} (C : Matrix I J ℕ)
    (Z : Matrix J J S) (h : ProtectedRoute k o blank (code P) (code Q) U)
    (p : FiniteM Z) (e : U*constM C=constM C*Z) :
    Anchored k o blank (code P) (code Q) C Z ∧ Both k o blank (code Pᵀ) (code Qᵀ) C 1 := by
  have t := h.1.select C Z p e
  have u := h.2.select C 1 FiniteM.one (by simp)
  rw [Matrix.one_mul] at t u
  rw [code_dual,code_dual]
  exact ⟨t,Both.one u⟩


end WilliamsSSE.Paper.Decoration
end
