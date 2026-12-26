import Paper.TimeEuclidPair

/-! # Preservation of completed rows and the uniform entry bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset
namespace ColumnBasis
variable {r m l k t j D : ℕ}
variable {C : Wide r m} {B : Pivot.Z r m} {p : Fin r} {v : Fin (r+m)}

structure Done (k : ℕ) (C : Wide r m) : Prop where
  pos (i : Fin r) : i.val < k → 0 < C i (slot m i)
  zero (i : Fin r) (j : Fin (r+m)) : i.val < k → i.val < j.val → C i j = 0

structure Ready (D k : ℕ) (C : Wide r m) : Prop where
  box : Box D C
  done : Done k C
  keep : Keep D k C

structure Live (D : ℕ) (p : Fin r) (C : Wide r m) : Prop where
  box : Box D C
  done : Done p.val C
  pos : 0 < C p (slot m p)
  keep : Keep D (p.val+1) C

theorem initial_ready (d : 0<D) (B : Pivot.Z r m) : Ready D 0 (initial D B) :=
  ⟨initial_box d B,⟨by intros;omega,by intros;omega⟩,initial_keep D B⟩

theorem Ready.live (s : Ready D p.val C) (d : 0<D) : Live D p C := by
  refine ⟨s.box,s.done,?_,fun i h => s.keep i (by omega)⟩
  have e := congrFun (s.keep p le_rfl) p
  rw [Pi.single_eq_same] at e
  change C p (slot m p) = (D:ℤ) at e
  omega

theorem remainder_row (C : Wide r m) (p : Fin r) (v : Fin (r+m)) :
    remainder C p v p = C p (slot m p) % C p v := by
  change C p (slot m p) - (C p (slot m p) / C p v) * C p v = _
  have := Int.emod_add_ediv_mul (C p (slot m p)) (C p v)
  omega

theorem exchange_row (D : ℕ) (C : Wide r m) (e : p.val < v.val) :
    exchange D C p v p v = C p (slot m p) % C p v := by
  change (exchange D C p v).col v p = _
  rw [exchange_active D C (by intro q;subst v;exact (lt_irrefl _ e)),
    shrink,if_neg (by omega),remainder_row]

theorem Done.exchange_above (s : Done p.val C) (e : p.val < v.val)
    (D : ℕ) (i : Fin r) (t : i.val < p.val) (j : Fin (r+m)) :
    exchange D C p v i j = C i j := by
  have u := s.zero i v t (t.trans e)
  have w := s.zero i (slot m p) t t
  simp only [exchange,of_apply]
  split
  next q => rw [q,u,w]
  split
  next q =>
    rw [shrink,if_neg (by omega),q,u]
    change C i (slot m p) - quotient C p v * C i v = 0
    rw [w,u,mul_zero,sub_zero]
  rfl

theorem Done.exchange (s : Done p.val C) (e : p.val < v.val) (D : ℕ) :
    Done p.val (exchange D C p v) := by
  constructor
  · intro i t;rw [s.exchange_above e D i t];exact s.pos _ t
  · intro i j a b;rw [s.exchange_above e D i a];exact s.zero _ _ a b

theorem Live.exchange (s : Live D p C) (e : p.val < v.val) (q : C p v ≠ 0) :
    Live D p (exchange D C p v) := by
  have t := s.box p v
  have w : 0<C p v := by omega
  have d : 0<(D:ℤ) := by omega
  refine ⟨?_,s.done.exchange e D,?_,exchange_keep s.keep q⟩
  · intro i j
    by_cases a : i.val < p.val
    · rw [s.done.exchange_above e D i a]
      exact s.box _ _
    by_cases b : j=slot m p
    · rw [b];exact (congrArg (fun x => 0≤x ∧ x≤(D:ℤ))
        (congrFun (exchange_pivot D C p v) i)).mpr (s.box i v)
    by_cases c : j=v
    · subst j
      by_cases z : i=p
      · rw [z,exchange_row D C e]
        exact ⟨Int.emod_nonneg _ q,(Int.emod_lt_of_pos _ w).le.trans t.2⟩
      have y : p.val+1 ≤ i.val := by omega
      simp only [ColumnBasis.exchange,of_apply,if_neg b,shrink,if_pos y]
      exact ⟨Int.emod_nonneg _ d.ne',(Int.emod_lt_of_pos _ d).le⟩
    simpa only [ColumnBasis.exchange,of_apply,if_neg b,if_neg c] using s.box i j
  change 0 < (ColumnBasis.exchange D C p v).col (slot m p) p
  rw [exchange_pivot]
  exact w

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
