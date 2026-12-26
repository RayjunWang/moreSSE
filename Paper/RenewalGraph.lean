import Paper.Periods

/-!
# Renewal graphs

Vertices 0 through m record the number of steps since the last return.
There are p(i+1) arrows from i to 0 and one from i to i+1 when it exists.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Renewal
open Williams Williams.Components Signed Periods Finset Matrix
variable {h m d k s : ℕ} {p : ℕ → ℕ}

def graph (m : ℕ) (p : ℕ → ℕ) : Mat (m+1) (m+1) :=
  of fun i j => if j = 0 then p (i.val+1) else if j.val=i.val+1 then 1 else 0

structure Band (h m : ℕ) (p : ℕ → ℕ) : Prop where
  pos : 0 < h
  wide : h+h ≤ m+2
  blank : ∀ r, r < h → p r = 0
  many : ∀ r, h ≤ r → r ≤ m+1 → 2 ≤ p r

theorem rise {i j : Fin (m+1)} (e : j.val = i.val+1) :
    graph m p i j = 1 := by
  have z : j ≠ 0 := by intro q; rw [q,Fin.val_zero] at e; omega
  simp [graph,z,e]

@[simp] theorem back (i : Fin (m+1)) : graph m p i 0 = p (i.val+1) := by simp [graph]

theorem walk (i : Fin (m+1)) (a : ℕ) (e : i.val+a < m+1) :
    (graph m p ^ a) i ⟨i.val+a,e⟩ ≠ 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    apply through (ih (by omega))
    exact (rise rfl).trans_ne one_ne_zero

theorem outward (j : Fin (m+1)) : (graph m p ^ j.val) 0 j ≠ 0 := by
  simpa using walk (p:=p) (0 : Fin (m+1)) j.val (by simpa using j.isLt)

theorem inward (b : Band h m p) (i : Fin (m+1)) :
    (graph m p ^ (m-i.val+1)) i 0 ≠ 0 := by
  rw [pow_succ]
  apply through (walk i _ (by omega))
  rw [back]
  exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (b.many _
    (by have := b.wide; simp;omega) (by simp;omega)))

theorem interval (b : Band h m p) (u : h ≤ k) (v : k ≤ m+1) :
    (graph m p ^ k) 0 0 ≠ 0 := by
  have := b.pos
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    apply through (outward ⟨k,by omega⟩)
    rw [back]
    exact (lt_of_lt_of_le (by decide : 0 < 2) (b.many _ u v)).ne'

theorem padding {k : ℕ} (b : Band h m p) (u : h ≤ k) : (graph m p ^ k) 0 0 ≠ 0 := by
  by_cases v : k ≤ m+1
  · exact interval b u v
  have := b.pos
  have := b.wide
  have q := padding (k:=k-h) b (by omega)
  rw [← Nat.sub_add_cancel u]
  exact path_join q (interval b le_rfl (by omega))
termination_by k

theorem primitive (b : Band h m p) : PrimitiveGraph (graph m p) := by
  refine ⟨inferInstance,h+m+m+1,by omega,fun i j => ?_⟩
  let l := m-i.val+1
  have u : h ≤ h+m+m+1-l-j.val := by unfold l; omega
  have v := path_join (path_join (inward b i) (padding b u)) (outward j)
  rwa [show m-i.val+1+(h+m+m+1-l-j.val)+j.val = h+m+m+1 by unfold l; omega] at v

end WilliamsSSE.Paper.Renewal
