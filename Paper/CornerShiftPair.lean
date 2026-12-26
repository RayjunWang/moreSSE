import Paper.CornerInteger

/-! # Reading an actual nonnegative shift equivalence from the two off-diagonal blocks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
open Matrix Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K P₀ : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [PartialOrder P₀]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l₁ : J → P₀} {l₂ : K → P₀}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ} {η θ q c : ℕ}

def combined (A : Matrix J J ℕ) (D : Matrix K K ℕ) := fromBlocks A 0 0 D

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem combined_int (A : Matrix J J ℕ) (D : Matrix K K ℕ) :
    ints (combined A D)=diagPair A D := by
  ext (i|i) (j|j) <;> simp [combined,diagPair]

theorem cast_signed {U : Matrix J K ℕ} {V : Matrix K J ℕ}
    (h : Signed (ints A) (ints D) (ints U) (ints V) m) : Lag A D U V m := by
  refine ⟨ints_inj ?_,ints_inj ?_,ints_inj ?_,ints_inj ?_⟩
  · rw [ints_mul,ints_mul,h.forward]
  · rw [ints_mul,ints_mul,h.reverse]
  · rw [ints_mul,ints_pow,h.first]
  rw [ints_mul,ints_pow,h.second]

theorem shift_pair (a : Linear.Frame A l₁ q) (d : Linear.Frame D l₂ q)
    (obs : Observation Λ o (combined A D) ψ η θ)
    (w : Clock Λ z (combined A D) ψ (Filtered.time (block_time a d)) q c)
    (u : Mark ψ (Filtered.time (block_time a d)) c e (Filtered.fst A D l₁ l₂))
    (v : Mark ψ (Filtered.time (block_time a d)) c f (Filtered.snd A D l₁ l₂)) (pq : 0<q)
    {p : Pair Λ z e f} (h : Cleared Λ z k p.forward p.back) (l : Both (combined A D) ψ j p) :
    let n := sizeTime c k j
    ∃ X Y, Reads ψ (Filtered.time (block_time a d)) n p.forward X ∧
      Reads ψ (Filtered.time (block_time a d)) n p.back Y ∧
      ∃ U V, ints U=X.val.toBlocks₁₂ ∧ ints V=Y.val.toBlocks₂₁ ∧ Lag A D U V (q*(n+n)) := by
  intro n
  obtain ⟨X,Y,i,r,t,g,m⟩ := natural_pair obs w u v pq h l
  have gx : Good X.val.toBlocks₁₂ := fun i j => g (.inl i) (.inr j)
  have gy : Good Y.val.toBlocks₂₁ := fun i j => m (.inr i) (.inl j)
  refine ⟨X,Y,i,r,_,_,ints_nat gx,ints_nat gy,cast_signed ?_⟩
  rw [ints_nat gx,ints_nat gy]
  exact (pair_out a d t).lag

def seBits (q c k j : ℕ) :=
  let n := c+k+1+j+1+0+1
  q+(n+n+1)

theorem se_bits {a b d w : ℕ} (p : Forms.Fits q a) (t : Forms.Fits c b)
    (s : Forms.Fits k d) (l : Forms.Fits j w) :
    let n := sizeTime c k j
    Forms.Fits (q*(n+n)) (seBits a b d w) := by
  have z := ((t.add s).add l).add Forms.oneBit
  exact p.mul (z.add z)

end WilliamsSSE.Paper.Corner
end
