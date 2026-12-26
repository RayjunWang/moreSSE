import Paper.ExplicitInput

/-! # The first three steps and the complete low-digit scan -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem read_bit (p : Read x n c y) (h : n < T) (b : y ≠ 0) (g : x ≤ m) :
    Track (device M T a) m 3 (front k (.scan (idx T c)) y)
      (front k (.scan (idx T (top (oddBit y) c))) (y/2)) := by
  have u := p.small.trans g
  exact .cons (fit u _) (next_scan p h b)
    (.cons (fit u _) (next_read p h.le)
      (.cons (fit u _) (next_pop _) (.nil (fit ((Nat.div_le_self ..).trans u) _))))

theorem read_path (p : Read x n c y) (h : n ≤ T) (g : x ≤ m) :
    Track (device M T a) m (3*n) ((device M T a).start x)
      (front k (.scan (idx T c)) y) := by
  induction p with
  | start => exact .nil (fit g (.scan (idx T 1)))
  | @take n c y p b ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (ih (by omega)).join (read_bit p h b g)

theorem stopped (T x : ℕ) :
    ∃ n c y, Read x n c y ∧ (n=T ∨ n<T ∧ y=0) := by
  induction T with
  | zero => exact ⟨0,1,x,.start,.inl rfl⟩
  | succ T ih =>
    obtain ⟨n,c,y,p,v⟩ := ih
    rcases v with rfl|⟨h,b⟩
    · by_cases g : y=0
      · exact ⟨_,_,_,p,.inr ⟨by omega,g⟩⟩
      exact ⟨_,_,_,p.take g,.inl rfl⟩
    exact ⟨_,_,_,p,.inr ⟨by omega,b⟩⟩

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
