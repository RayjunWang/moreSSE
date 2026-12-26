import Paper.Routes

/-! # Finite termination in the number of incident vertices -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Routes
variable {V M : Type} {x y z : V} {a b c d : M} {n : ℕ}
variable {g : List (Link V M)} {e : Link V M}

def Adj (g : List (Link V M)) (x y : V) : Prop := ∃ e ∈ g, x=e.src ∧ y=e.dst

theorem Trail.path [Monoid M] (h : Trail g x y a b) : ∃ k, Search.Path (Adj g) k x y := by
  induction h with
  | idle _ => exact ⟨0,Search.idle _ _ _⟩
  | atom u => exact ⟨1,Search.one.mpr (.inr ⟨_,u,rfl,rfl⟩)⟩
  | join _ _ i j =>
    obtain ⟨m,p⟩ := i
    obtain ⟨k,q⟩ := j
    exact ⟨_,p.join q⟩

variable [DecidableEq V]

def vertices (g : List (Link V M)) (x : V) := (x :: g.map Link.dst).toFinset

theorem simple {m : ℕ} (w : Search.Path (Adj g) m x y)
    (h : ∀ k, k < m → ¬ Search.Path (Adj g) k x y) : m ≤ (vertices g x).card := by
  obtain ⟨f,rfl,rfl,s⟩ := w
  have t (i : ℕ) (l : i ≤ m) : f i ∈ vertices g (f 0) := by
    induction i with
    | zero => simp [vertices]
    | succ i ih =>
      rcases s i l with u | ⟨e,r,_,v⟩
      · rw [← u]
        exact ih (by omega)
      · rw [v,vertices,List.mem_toFinset,List.mem_cons]
        exact Or.inr (List.mem_map.mpr ⟨e,r,rfl⟩)
  let u (i : Fin m) : ↥(vertices g (f 0)) := ⟨f i.val,t i i.isLt.le⟩
  have unique (i j : Fin m) (q : i.val < j.val) (v : f i.val = f j.val) : False := by
    obtain ⟨k,r,p⟩ := Search.shorter f s q j.isLt.le v
    exact h _ r p
  have z : Function.Injective u := by
    intro i j a
    have e : f i.val = f j.val := congrArg Subtype.val a
    rcases lt_trichotomy i.val j.val with p|p|p
    · exact (unique _ _ p e).elim
    · exact Fin.ext p
    · exact (unique _ _ p e.symm).elim
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective u z

theorem short (h : ∃ k, Search.Path (Adj g) k x y) :
    Search.Path (Adj g) (vertices g x).card x y := by
  classical
  have w := Nat.find_spec h
  exact w.mono (simple w fun _ => Nat.find_min h)

variable [Monoid M]

theorem recorded (h : Search.Path (Adj g) n x y) : ∃ p, look y (run g x n) = some p := by
  induction n generalizing y with
  | zero =>
    rw [Search.zero] at h
    exact h ▸ ⟨_,root g x 0⟩
  | succ n ih =>
    obtain ⟨z,q,l⟩ := Search.Path.split (m:=n) (n:=1) h
    obtain ⟨p,w⟩ := ih q
    rw [run]
    rcases Search.one.mp l with rfl | ⟨e,r,rfl,rfl⟩
    · exact listed (List.mem_append_left _ (found w))
    · exact listed (p:=(p.1*e.go,e.back*p.2)) (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨e,r,by rw [extend,w];rfl⟩))

def route (g : List (Link V M)) (x y : V) : Option (M × M) :=
  look y (run g x (vertices g x).card)

theorem complete (h : Trail g x y a b) : ∃ p, route g x y = some p := recorded (short h.path)
theorem sound {p : M × M} (h : route g x y = some p) : Trail g x y p.1 p.2 := read (found h)
theorem start (g : List (Link V M)) (x : V) : route g x x = some (1,1) := root ..

end WilliamsSSE.Paper.Routes
