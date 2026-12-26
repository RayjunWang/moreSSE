import Paper.ScanBoard

/-! # Admissibility of the two symbols at every crossing -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Scan
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Paper.Residues
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r l : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}
variable {F : Board l N} {U : RingAt N}

structure Good (h : 0 < N) (F : Board l N) (k : ℕ) : Prop where
  diag (i j : Fin l) : k ≤ i.val → k ≤ j.val → aug h (F.a i j) = if i=j then 1 else 0
  col (i : Fin l) : aug h (F.b i) = 0
  endpt : aug h F.e = 1

theorem good_start (h : 0 < N) (R : Matrix (Fin n) (Fin l) ℤ) (S : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) : Good h (start N R S i) 0 := by
  constructor
  · intro i j _ _;simp [start,aug_zero,apply_ite]
  · intro k;simp [start,aug_zero]
  simp [start]

theorem Good.next (g : Good h F k) (v : k < l) :
    Good h (step F ⟨k,v⟩) (k+1) := by
  constructor
  · intro i j a b
    have ne : i ≠ ⟨k,v⟩ := fun e => by have := congrArg Fin.val e;dsimp at this;omega
    simp [step,g.diag i j (by omega) (by omega),g.diag i ⟨k,v⟩ (by omega) le_rfl,ne]
  · intro i;simp [step,g.col]
  simp [step,g.col,g.endpt]

theorem good_through (g : Good h F 0) (v : k ≤ l) : Good h (through F k) k := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [through_succ _ v]
    exact (ih (by omega)).next v

def det (a b c e : RingAt N) := a*e-b*c

def crossing (h : 0 < N) (a b c e : RingAt N) :=
  digit h (-b) (c*recip (det a b c e)) +
    digit h a ((1-det a b c e*recip a)*recip a)

theorem legal {e c : RingAt N} (f : aug h a=1) (g : aug h b=0) (w : aug h e=1) :
    aug h (det a b c e)=1 ∧ Permitted h (-b) (c*recip (det a b c e)) ∧
      Permitted h a ((1-det a b c e*recip a)*recip a) := by
  simp [Permitted,det,g,f,w,aug_recip f]

def reward (h : 0 < N) (F : Board l N) (k : Fin l) :=
  crossing h (F.a k k) (F.b k) (F.c k) F.e

def score (h : 0 < N) (F : Board l N) :=
  ∑ k : Fin l, reward h (through F k.val) k

def total (h : 0 < N) (R : Matrix (Fin n) (Fin l) ℤ) (S : Matrix (Fin l) (Fin n) ℤ) :=
  ∑ i : Fin n, score h (start N R S i)

end WilliamsSSE.Paper.Scan
end
