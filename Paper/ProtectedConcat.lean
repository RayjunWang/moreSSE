import Paper.ProtectedLoops

/-! # Concatenating the loop choices with a final return to base -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

def append (p : ℕ) (x y : Seq m) : Seq m := fun i => if i<p then x i else y (i-p)

theorem join {i j l : Fin m} (f : Segment A p i j x) (g : Segment A r j l y) :
    Segment A (p+r) i l (append p x y) := by
  have e {n : ℕ} (a : n ≤ p) : (append p x y n).1 = (x n).1 := by
    rcases a.eq_or_lt with h|h
    · subst n; simp [append,f.dst,g.src]
    simp [append,h]
  refine ⟨(e (Nat.zero_le _)).trans f.src,by simp [append,g.dst],?_⟩
  intro n h
  by_cases a : n<p
  · rw [e a]
    simpa [append,a] using f.ok _ a
  have v : ¬n+1<p := by omega
  simp only [append,if_neg a,if_neg v,show n+1-p=n-p+1 by omega]
  exact g.ok _ (by omega)

theorem concat (c : Binary A p) (g : Segment A r c.base c.base y) (z : Bits b) :
    ∃ x, Segment A (b*p+r) c.base c.base x ∧
      (∀ i : Fin b, ∀ j < p, x (i.val*p+j) = c.step (z i) j) ∧
      ∀ j, x (b*p+j) = y j := by
  induction b with
  | zero => exact ⟨y,by simpa using g,fun i => Fin.elim0 i,by simp⟩
  | succ b ih =>
    obtain ⟨x,t,h,e⟩ := ih (fun i => z i.succ)
    refine ⟨append p (c.step (z 0)) x,?_,?_,?_⟩
    · rw [Nat.succ_mul,add_comm (b*p) p,add_assoc]
      exact join (c.legal _) t
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro j l
        simp [append,l]
      intro i j l
      simp only [Fin.val_succ,Nat.succ_mul,append]
      rw [if_neg (by omega),show i.val*p+p+j-p=i.val*p+j by omega]
      exact h i j l
    intro j
    rw [Nat.succ_mul,append,if_neg (by omega),show b*p+p+j-p=b*p+j by omega,e]

end WilliamsSSE.Paper.Protected
end
