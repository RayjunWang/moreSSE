import Paper.ScanPolynomial

/-! # A symbol modulus suffices for every pair of rectangles -/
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

variable {G : Board l N} {i : Fin N}

theorem same_reward (m : Uniform h i q) (g : Same (R:=RingAt N ⧸ Ideal.span {(q : RingAt N)}) (red N q) F G)
    (k : Fin l) (v : Good h F k.val) (w : Good h G k.val) :
    reward h F k i = reward h G k i := by
  have a := legal (c:=F.c k) (show aug h (F.a k k)=1 by
    rw [v.diag k k le_rfl le_rfl,if_pos rfl]) (v.col k) v.endpt
  have b := legal (c:=G.c k) (show aug h (G.a k k)=1 by
    rw [w.diag k k le_rfl le_rfl,if_pos rfl]) (w.col k) w.endpt
  rw [reward,reward,crossing,crossing,Pi.add_apply,Pi.add_apply]
  have hg := map_geo (R:=RingAt N ⧸ Ideal.span {(q : RingAt N)}) (red N q)
  congr 1
  · apply m b.2.1 a.2.1 <;> rw [← reduces] <;>
      simp only [map_neg,map_mul,recip,det,hg,map_sub,g.a,g.b,g.c,g.e]
  apply m b.2.2 a.2.2 <;> rw [← reduces] <;>
    simp only [map_mul,recip,det,hg,map_sub,g.a,g.b,g.c,g.e]

theorem same_score (m : Uniform h i q) (g : Same (R:=RingAt N ⧸ Ideal.span {(q : RingAt N)}) (red N q) F G)
    (v : Good h F 0) (w : Good h G 0) : score h F i = score h G i := by
  rw [score,score,Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun k _ =>
    same_reward m (g.through _) k (good_through v k.isLt.le) (good_through w k.isLt.le)

def StableAt (h : 0 < N) (i : Fin N) (q : ℕ) :=
  ∀ {n l : ℕ} {A B : Matrix (Fin n) (Fin l) ℤ} {C D : Matrix (Fin l) (Fin n) ℤ},
    Equivalent q A B → Equivalent q C D → total h A C i = total h B D i

theorem stable (m : Uniform h i q) : StableAt h i q := by
  intro n l A B C D g w
  rw [total,total,Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun k _ =>
    same_score m (same_start g w k) (good_start ..) (good_start ..)

end WilliamsSSE.Paper.Scan
end
