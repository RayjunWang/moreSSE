import Paper.PartnerFrame

/-! # A telescoping reverse matrix for simultaneous diagonal replacement -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}

def series (B : Matrix J J ℕ) (Y : Matrix J I ℕ) (P : Matrix I I ℕ) :
    ℕ → Matrix J I ℕ
  | 0 => 0
  | n+1 => B * series B Y P n + Y * P^n

theorem slide (B : Matrix J J ℕ) (Y : Matrix J I ℕ) (P : Matrix I I ℕ) (n : ℕ) :
    B * series B Y P n + Y * P^n = B^n * Y + series B Y P n * P := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series]
    conv_lhs => rw [ih]
    rw [Matrix.mul_add,← Matrix.mul_assoc B (B^n),← pow_succ',
      Matrix.add_mul,Matrix.mul_assoc Y,← pow_succ,Matrix.mul_assoc B,add_assoc]

omit [DecidableEq J] in
theorem transfer_left (p : P * H = H * Q) (Y : Matrix J I ℕ) (n : ℕ) :
    P^n + H * series (Q + Y*H) Y P n = (P + H*Y)^n := by
  have a : H * (Q + Y*H) = (P + H*Y) * H := by
    rw [Matrix.mul_add,Matrix.add_mul,p,Matrix.mul_assoc]
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [pow_succ' (P + H*Y),← ih,Matrix.mul_add (P + H*Y),
      Matrix.add_mul P (H*Y),series,Matrix.mul_add,
      ← Matrix.mul_assoc H (Q+Y*H),a,Matrix.mul_assoc (P+H*Y),pow_succ',Matrix.mul_assoc H]
    ac_rfl

theorem transfer_right (p : P * H = H * Q) (Y : Matrix J I ℕ) (n : ℕ) :
    Q^n + series (Q + Y*H) Y P n * H = (Q + Y*H)^n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [pow_succ' (Q + Y*H),← ih,Matrix.mul_add,Matrix.add_mul Q (Y*H),
      series,Matrix.add_mul,Matrix.mul_assoc Y (P^n),Components.commute p,
      pow_succ',Matrix.mul_assoc (Q + Y*H),Matrix.mul_assoc Y H]
    ac_rfl

theorem transfer (p : Lag P Q H V n) (Y : Matrix J I ℕ) :
    Lag (P + H*Y) (Q + Y*H) H (V + series (Q + Y*H) Y P n) n := by
  refine ⟨by rw [Matrix.add_mul,Matrix.mul_add,p.left,Matrix.mul_assoc],?_,?_,?_⟩
  · let D := series (Q+Y*H) Y P n
    have s : (Q+Y*H) * D + Y * P^n = (Q+Y*H)^n * Y + D * P := slide _ _ _ _
    have b : (Q+Y*H)^n * Y = Q^n * Y + D*(H*Y) := by
      rw [← transfer_right p.left,Matrix.add_mul,Matrix.mul_assoc]
    rw [b] at s
    rw [Matrix.mul_add,Matrix.add_mul Q (Y*H),p.right,Matrix.mul_assoc Y H,p.first,
      Matrix.add_mul V,Matrix.mul_add V,← Matrix.mul_assoc V H,p.last,
      Matrix.mul_add _ P (H*Y)]
    change V*P + Y*P^n + (Q+Y*H)*D = V*P + Q^n*Y + (D*P + D*(H*Y))
    rw [add_assoc (V*P),add_comm (Y*P^n),s]
    ac_rfl
  · rw [Matrix.mul_add,p.first,transfer_left p.left]
  · rw [Matrix.add_mul,p.last,transfer_right p.left]

end WilliamsSSE.Paper.Joint
