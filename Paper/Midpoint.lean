import Paper.Reach

/-!
# The midpoint calculation

The tests scan the vertices by a descending counter. No graph or list
of vertices is constructed. Width counts the vertices. Depth and the
remaining length are separate, so arbitrary bounds can be queried.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Search

variable {v : ℕ}

def scan (test : Fin v → Bool) : (n : ℕ) → n ≤ v → Bool
  | 0, _ => false
  | n+1, h => if test ⟨n,h⟩ then true else scan test n (by omega)

theorem scan_iff (f : Fin v → Bool) (n : ℕ) (h : n ≤ v) :
    scan f n h = true ↔ ∃ a, a.val < n ∧ f a = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    split
    next p =>
      exact iff_of_true rfl ⟨_,by exact Nat.lt_succ_self _,p⟩
    next p =>
      rw [ih]
      constructor
      · rintro ⟨a,q,r⟩
        exact ⟨a,by omega,r⟩
      · rintro ⟨a,q,r⟩
        have hne : a.val ≠ n := by
          intro e
          rw [show a = ⟨n,h⟩ from Fin.ext e] at r
          exact p r
        exact ⟨a,by omega,r⟩

def someVertex (test : Fin v → Bool) : Bool := scan test v le_rfl

theorem someVertex_iff (f : Fin v → Bool) : someVertex f = true ↔ ∃ a, f a = true := by
  rw [someVertex,scan_iff]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,a.isLt,h⟩⟩

abbrev Graph (v : ℕ) := Fin v → Fin v → Bool
def edges (e : Graph v) (x y : Fin v) : Prop := e x y = true

def midpoint (e : Graph v) : ℕ → ℕ → Fin v → Fin v → Bool
  | 0, n, x, y => x == y || (n != 0 && e x y)
  | d+1, n, x, y =>
      someVertex fun z =>
        midpoint e d (n/2) x z && midpoint e d (n - n/2) z y

theorem midpoint_iff (e : Graph v) (d n : ℕ) (h : n ≤ 2^d) (x y : Fin v) :
    midpoint e d n x y = true ↔ Path (edges e) n x y := by
  induction d generalizing n x y with
  | zero =>
    rw [pow_zero] at h
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simp [midpoint,zero]
    · simp [midpoint,one,Next,edges]
  | succ d ih =>
    rw [pow_succ] at h
    rw [midpoint,someVertex_iff]
    simp only [Bool.and_eq_true,ih (n/2) (by omega),ih (n-n/2) (by omega)]
    have he : n/2+(n-n/2) = n := by omega
    constructor
    · rintro ⟨z,a,b⟩
      exact he ▸ a.join b
    · intro p
      exact (show Path (edges e) (n/2+(n-n/2)) x y from he.symm ▸ p).split

def bounded (e : Graph v) (n : ℕ) (x y : Fin v) : Bool := midpoint e (Nat.clog 2 n) n x y

theorem bounded_iff (e : Graph v) (n : ℕ) (x y : Fin v) :
    bounded e n x y = true ↔ Path (edges e) n x y :=
  midpoint_iff _ _ _ (Nat.le_pow_clog (by decide) _) _ _

def reachable (e : Graph v) (x y : Fin v) : Bool := bounded e (v-1) x y

theorem reachable_iff (e : Graph v) (x y : Fin v) :
    reachable e x y = true ↔ Relation.ReflTransGen (edges e) x y := by
  rw [reachable,bounded_iff,finite (v-1) (by rw [Fintype.card_fin]; omega)]

/-- Deterministic choice of a predecessor in a shortest path. -/
def predecessor (e : Graph v) (n : ℕ) (x y : Fin v) (z : Fin v) : Bool :=
  bounded e n x z && e z y

theorem predecessor_iff (e : Graph v) (n : ℕ) (x y z : Fin v) :
    predecessor e n x y z = true ↔ Path (edges e) n x z ∧ edges e z y := by
  rw [predecessor,Bool.and_eq_true,bounded_iff]
  rfl

theorem shortest_predecessor (e : Graph v) (n : ℕ) (x y : Fin v)
    (p : Path (edges e) (n+1) x y) (h : ¬ Path (edges e) n x y) :
    someVertex (predecessor e n x y) = true := by
  obtain ⟨z,r,q⟩ := Path.split p
  rcases one.mp q with rfl | t
  · exact (h r).elim
  · exact (someVertex_iff _).mpr ⟨z,(predecessor_iff ..).mpr ⟨r,t⟩⟩

theorem shortest_decrease (e : Graph v) {n m : ℕ} {x y z : Fin v}
    (h : ¬Path (edges e) n x y) (f : predecessor e n x y z = true)
    (q : Path (edges e) m x z) : n ≤ m := by
  by_contra! k
  have w := (predecessor_iff ..).mp f
  exact h ((q.join (one.mpr (.inr w.2))).mono k)

end WilliamsSSE.Paper.Search
