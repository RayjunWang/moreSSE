import Paper.JointSum

/-! # Comparing two simultaneous choices of diagonal arrows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {X Y : Fin m → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
  {D : ∀ i, Matrix (X i) (X i) ℕ} {T : ∀ i, Matrix (Y i) (Y i) ℕ}
  {L : ∀ i, Matrix (X i) (Y i) ℕ} {W : ∀ i, Matrix (Y i) (X i) ℕ}

theorem sum_realizes
    (s : Lag (blockDiagonal' D) (blockDiagonal' T) (blockDiagonal' L)
      (blockDiagonal' W) n)
    (x : Recurrent (blockDiagonal' D)) (y : Recurrent (blockDiagonal' T))
    (w : Realizes (blockDiagonal' D) (blockDiagonal' T) (blockDiagonal' L)) (i : Fin m) :
    Realizes (D i) (T i) (L i) := by
  have t := blocks s (on_sum D).filtered (on_sum T).filtered (on_sum L).filtered
    (on_sum W).filtered x y w i
  have p := t.change (inside X i) (inside Y i)
  rw [show block grade i i (blockDiagonal' D) = matched grade grade i (blockDiagonal' D)
        from rfl,
      show block grade i i (blockDiagonal' T) = matched grade grade i (blockDiagonal' T)
        from rfl,sum_block,sum_block,sum_block] at p
  exact p

def total (x : ∀ i, Mark (D i)) := ∑ i, (x i).n

def reverse (x : ∀ i, Mark (D i)) (i : Fin m) :=
  (x i).B^(total x - (x i).n) * (x i).V

theorem common (x : ∀ i, Mark (D i)) (i : Fin m) :
    Lag (D i) (x i).B (x i).U (reverse x i) (total x) := by
  have b : (x i).n ≤ total x :=
    Finset.single_le_sum (f:=fun i => (x i).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have t := (x i).lag.delay (total x - (x i).n)
  rw [Nat.sub_add_cancel b] at t
  exact t

def together (x : ∀ i, Mark (D i)) : Mark (blockDiagonal' D) :=
  tagged (sum_live fun i => (x i).live) (sum_lag (common x))

theorem recover (x y : ∀ i, Mark (D i)) (t : Same (together x) (together y)) (i : Fin m) :
    Same (x i) (y i) := by
  have s := sum_lag fun i => compose (common x i).flip (common y i)
  have w : Realizes (blockDiagonal' fun i => (x i).B) (blockDiagonal' fun i => (y i).B)
      (blockDiagonal' fun i => reverse x i * (y i).U) := by
    rw [blockDiagonal'_mul]
    exact t
  have f := sum_realizes s (together x).live (together y).live w i
  rw [reverse,Matrix.mul_assoc,undelay] at f
  exact f

end WilliamsSSE.Paper.Joint
end
