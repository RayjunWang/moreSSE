import Paper.ScanSymbol

/-! # Every entry of a Schur scan is a polynomial at fixed precision -/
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

variable {G : Board l N} {f : RingAt N →+* R}

structure Same (f : RingAt N →+* R) (F G : Board l N) : Prop where
  a (i j : Fin l) : f (F.a i j) = f (G.a i j)
  b (i : Fin l) : f (F.b i) = f (G.b i)
  c (i : Fin l) : f (F.c i) = f (G.c i)
  e : f F.e = f G.e

theorem map_geo (f : RingAt N →+* R) (x : RingAt N) (k : ℕ) :
    f (geometric x k) = geometric (f x) k := by
  induction k with
  | zero => simp [geometric]
  | succ k ih => rw [geometric,map_add,map_one,map_mul,ih,geometric]

theorem Same.step (g : Same f F G) (k : Fin l) :
    Same f (Scan.step F k) (Scan.step G k) := by
  constructor <;> intros <;>
    simp only [Scan.step,recip,map_sub,map_mul,map_geo,g.a,g.b,g.c,g.e]

theorem Same.through (g : Same f F G) (k : ℕ) :
    Same f (Scan.through F k) (Scan.through G k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    by_cases v : k<l
    · rw [through_succ _ v,through_succ _ v]
      exact ih.step _
    simp only [Scan.through,dif_neg v,ih]

def Equivalent (q : ℕ) (A B : Matrix (Fin n) (Fin l) ℤ) :=
  ∀ i j, (q : ℤ) ∣ A i j - B i j

def red (N q : ℕ) : RingAt N →+* (RingAt N ⧸ Ideal.span {(q : RingAt N)}) := Ideal.Quotient.mk (Ideal.span {(q : RingAt N)})

theorem reduces : red N q x = red N q y ↔ (q:RingAt N) ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem reduces_int {x y : ℤ} (g : (q:ℤ) ∣ x-y) :
    red N q (x:RingAt N) = red N q (y:RingAt N) := by
  rw [reduces,← Int.cast_sub]
  obtain ⟨a,v⟩ := g
  rw [v,Int.cast_mul,Int.cast_natCast]
  exact dvd_mul_right _ _

theorem same_start {A B : Matrix (Fin n) (Fin l) ℤ} {C D : Matrix (Fin l) (Fin n) ℤ}
    (g : Equivalent q A B) (u : Equivalent q C D) (i : Fin n) :
    Same (R:=RingAt N ⧸ Ideal.span {(q : RingAt N)}) (red N q) (start N A C i) (start N B D i) := by
  have r := fun i j => reduces_int (N:=N) (g i j)
  have s := fun i j => reduces_int (N:=N) (u i j)
  constructor
  · intro k j
    simp only [start,map_sub,map_mul,map_sum,apply_ite (red N q),
      r,s]
  · intro k;simp only [start,map_neg,map_mul,s]
  · intro k;simp only [start,map_neg,r]
  rfl

end WilliamsSSE.Paper.Scan
end
