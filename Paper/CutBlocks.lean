import Paper.CutCarried

/-! # Block action of a simultaneous entrance route and of a mark shear -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ

def gate (P : Matrix I J ℕ) : B := fromBlocks 0 P 0 0

def core (J : Type) (E : M) : Matrix (I ⊕ J) (I ⊕ J) ℕ := fromBlocks E 0 0 0

omit [DecidableEq I] [DecidableEq J] in
theorem gate_sq (P : Matrix I J ℕ) : gate P * gate P = 0 := by
  simp only [gate,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,fromBlocks_zero]

omit [DecidableEq I] [DecidableEq J] in
theorem core_sq {E : M} (h : E*E=0) : core J E * core J E = 0 := by
  simp only [core,fromBlocks_multiply,h,Matrix.zero_mul,Matrix.mul_zero,add_zero,fromBlocks_zero]

omit [DecidableEq I] [DecidableEq J] in
theorem gate_core (P : Matrix I J ℕ) (E : M) : gate P * core J E = 0 := by
  simp only [gate,core,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,fromBlocks_zero]

theorem move_gate (P : Matrix I J ℕ) (a : ℕ) :
    move (gate P) a * constM (first I J) = constM (first I J) * (1 : Matrix I I S) := by
  have e : gate P * first I J = 0 := by
    simp only [first,gate,blocks_vcat,Matrix.zero_mul,Matrix.mul_zero,add_zero,v_zero]
  rw [move,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,← constM_mul,
    e,constM_zero,smul_zero,add_zero]

theorem move_core (E : M) (a : ℕ) :
    move (core J E) a * constM (first I J) = constM (first I J) * move E a := by
  have e : core J E * first I J = first I J * E := by
    rw [first_mul,first,core,blocks_vcat]
    simp
  rw [move,move,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,← constM_mul,← constM_mul,e]

theorem selected {P : B} (h : ProtectedRoute k (paint o c J) c F G (move P a))
    (eq : move P a * constM (first I J) = constM (first I J) * U)
    (p : FiniteM U) (q : FiniteM V) (r : U*V=1) (s : V*U=1) :
    Carried k o c F G U 1 := by
  have l := h.1.select _ _ p eq
  have b := h.2.select (first I J) 1 FiniteM.one (by rw [Matrix.one_mul,Matrix.mul_one])
  rw [Matrix.one_mul] at l b
  refine ⟨Both.make l q r s,?_⟩
  rw [transpose_one]
  exact .one b

theorem add_one (p : FiniteList F) (P : Matrix I J ℕ) (a : ℕ) (safe : k ≤ a) :
    Carried k o c (fun n => F n + pulse (gate P) a n) (reroute a (gate P) F) 1 1 :=
  selected (Decoration.route_action p (gate_sq P) a (.inl safe)) (move_gate _ _)
    FiniteM.one FiniteM.one (Matrix.one_mul _) (Matrix.one_mul _)

end WilliamsSSE.Paper.Cuts
end
