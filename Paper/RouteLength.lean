import Paper.RouteLoops

/-! # Length bounds on the actual witnesses returned by the graph algorithm -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Routes
variable {V M : Type} {x y z : V} {a b c d : M} {n : ℕ}
variable {g : List (Link V M)} {e : Link V M}

variable [Monoid M] {m k : ℕ}

inductive Walk (g : List (Link V M)) : ℕ → V → V → M → M → Prop where
  | idle (x : V) : Walk g 0 x x 1 1
  | atom {e : Link V M} : e ∈ g → Walk g 1 e.src e.dst e.go e.back
  | join {x y z : V} {a b c d : M} {n m : ℕ} :
      Walk g n x y a b → Walk g m y z c d → Walk g (n+m) x z (a*c) (d*b)

theorem Walk.trail (h : Walk g n x y a b) : Trail g x y a b := by
  induction h with
  | idle => exact .idle _
  | atom u => exact .atom u
  | join _ _ i j => exact i.join j

theorem Walk.flip (l : TwoWay g) (h : Walk g n x y a b) : Walk g n y x b a := by
  induction h with
  | idle => exact .idle _
  | atom u => exact .atom (l.rev _ u)
  | join _ _ i j => rw [add_comm];exact j.join i

variable [DecidableEq V]

theorem measure (h : (y,a,b) ∈ run g x n) : ∃ m ≤ n, Walk g m x y a b := by
  induction n generalizing y a b with
  | zero =>
    simp [run] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨0,le_rfl,.idle _⟩
  | succ n ih =>
    rw [run,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨m,t,p⟩ := ih h
      exact ⟨m,Nat.le_succ_of_le t,p⟩
    obtain ⟨l,u,v⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨r,s⟩,t,w⟩ := Option.map_eq_some_iff.mp v
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj w |>.imp_right Prod.mk.inj
    obtain ⟨m,j,q⟩ := ih (found t)
    exact ⟨m+1,Nat.succ_le_succ j,q.join (.atom u)⟩

theorem length {p : M × M} (h : route g x y = some p) :
    ∃ m ≤ (vertices g x).card, Walk g m x y p.1 p.2 := measure (found h)

theorem closed (l : TwoWay g) (h : a ∈ generators g x) :
    ∃ b m, m ≤ 2*(vertices g x).card+1 ∧ Walk g m x x a b := by
  obtain ⟨e,u,c⟩ := List.mem_filterMap.mp h
  obtain ⟨p,t,c⟩ := Option.bind_eq_some_iff.mp c
  obtain ⟨q,z,rfl⟩ := Option.map_eq_some_iff.mp c
  obtain ⟨m,b,i⟩ := length t
  obtain ⟨n,w,j⟩ := length z
  exact ⟨_,m+1+n,by omega,(i.join (.atom u)).join (j.flip l)⟩

end WilliamsSSE.Paper.Routes
