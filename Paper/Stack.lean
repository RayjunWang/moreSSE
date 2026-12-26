import Paper.Midpoint
import Mathlib.Logic.Function.Iterate

/-!
# An explicit deterministic stack for bounded reachability

Vertices and the edge test are input data. The contents of the stack,
the largest counters and the exact control transitions are specified.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper

namespace Space

variable {α : Type*} {f : α → α} {ok : α → Prop} {a b c : α}

/-- A finite run with a bound on the stored data at every instant. -/
def Run (f : α → α) (ok : α → Prop) (a b : α) : Prop :=
  ∃ n, f^[n] a = b ∧ ∀ i, i ≤ n → ok (f^[i] a)

theorem Run.skip (h : ok a) : Run f ok a a :=
  ⟨0,rfl,by intro i hi; obtain rfl : i = 0 := (by omega); exact h⟩

theorem Run.cons (h : ok a) (e : f a = b) (v : Run f ok b c) : Run f ok a c := by
  obtain ⟨n,u,w⟩ := v
  refine ⟨n+1,by rw [Function.iterate_succ_apply,e,u],?_⟩
  rintro (_|i) hi
  · exact h
  · rw [Function.iterate_succ_apply,e]
    exact w i (by omega)

theorem Run.thenRun (u : Run f ok a b) (w : Run f ok b c) : Run f ok a c := by
  obtain ⟨m,rfl,p⟩ := u
  obtain ⟨n,rfl,q⟩ := w
  refine ⟨n+m,Function.iterate_add_apply ..,?_⟩
  intro i hi
  by_cases l : i ≤ m
  · exact p i l
  have e : i = (i-m)+m := by omega
  rw [e,Function.iterate_add_apply]
  exact q _ (by omega)

end Space

namespace Search

open Space
variable {v m D d n : ℕ}

structure Frame (v : ℕ) where
  d : ℕ
  n : ℕ
  x : Fin v
  y : Fin v
  z : Fin v
  left : Bool

inductive Task (v : ℕ) where
  | call : ℕ → ℕ → Fin v → Fin v → Task v
  | loop : ℕ → ℕ → Fin v → Fin v → ℕ → Task v
  | ret : Bool → Task v

abbrev State (v : ℕ) := Task v × List (Frame v)

open _root_.WilliamsSSE.Paper.Search.Task

def step (e : Graph v) : State v → State v
  | (call 0 n x y,s) => (ret (x == y || (n != 0 && e x y)),s)
  | (call (d+1) n x y,s) => (loop d n x y v,s)
  | (loop _ _ _ _ 0,s) => (ret false,s)
  | (loop d n x y (i+1),s) =>
      if h : i < v then
        (call d (n/2) x ⟨i,h⟩,⟨d,n,x,y,⟨i,h⟩,true⟩::s)
      else (ret false,s)
  | (ret b,[]) => (ret b,[])
  | (ret false,t::s) => (loop t.d t.n t.x t.y t.z.val,s)
  | (ret true,t::s) =>
      if t.left then (call t.d (t.n-t.n/2) t.z t.y,{t with left := false}::s)
      else (ret true,s)

def Fits (D m : ℕ) (a : State v) : Prop :=
  a.2.length ≤ D ∧ (∀ t ∈ a.2, t.d ≤ D ∧ t.n ≤ m) ∧
    match a.1 with
    | call d n _ _ => d ≤ D ∧ n ≤ m
    | loop d n _ _ i => d ≤ D ∧ n ≤ m ∧ i ≤ v
    | ret _ => True

variable {e : Graph v} {x y : Fin v} {s : List (Frame v)}

def StackFits (D m : ℕ) (s : List (Frame v)) : Prop :=
  ∀ t ∈ s, t.d ≤ D ∧ t.n ≤ m

theorem StackFits.push (h : StackFits D m s) (hd : d ≤ D) (hn : n ≤ m) (z : Fin v) (b : Bool) :
    StackFits D m (⟨d,n,x,y,z,b⟩::s) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|q
  · exact ⟨hd,hn⟩
  · exact h _ q

theorem finish (h : StackFits D m s) (hs : s.length ≤ D) (b : Bool) :
    Fits D m (ret b,s) := ⟨hs,h,trivial⟩

/-- Precondition for all subcalls of depth d. -/
def Correct (e : Graph v) (m D d : ℕ) : Prop :=
  ∀ (n : ℕ) (x y : Fin v) (s : List (Frame v)), n ≤ m → d+s.length ≤ D → StackFits D m s →
    Run (step e) (Fits D m) (call d n x y,s) (ret (midpoint e d n x y),s)

def halves (e : Graph v) (d n : ℕ) (x y z : Fin v) :=
  midpoint e d (n/2) x z && midpoint e d (n-n/2) z y

theorem loop_correct (h : StackFits D m s) (hn : n ≤ m) (hs : d+1+s.length ≤ D)
    (ih : Correct e m D d) (x y : Fin v) (i : ℕ) (hi : i ≤ v) :
    Run (step e) (Fits D m) (loop d n x y i,s) (ret (scan (halves e d n x y) i hi),s) := by
  have hl : s.length ≤ D := by omega
  have hd : d ≤ D := by omega
  induction i with
  | zero =>
    refine Run.cons ⟨hl,h,hd,hn,Nat.zero_le _⟩ rfl ?_
    exact Run.skip (finish h hl false)
  | succ i rec =>
    let z : Fin v := ⟨i,hi⟩
    let t (b : Bool) : Frame v := ⟨d,n,x,y,z,b⟩
    have u (b : Bool) : StackFits D m (t b::s) := h.push hd hn z b
    have a (b : Bool) : d+(t b::s).length ≤ D := by simp; omega
    have k (b : Bool) : (t b::s).length ≤ D := by simp; omega
    have l := ih (n/2) x z (t true::s) (by omega) (a true) (u true)
    have r := ih (n-n/2) z y (t false::s) (by omega) (a false) (u false)
    have b := rec (show i ≤ v by omega)
    refine Run.cons ⟨hl,h,hd,hn,hi⟩ ?_ (l.thenRun ?_)
    · rw [step,dif_pos (show i<v from hi)]
    · cases el : midpoint e d (n/2) x z with
      | false =>
        have f : halves e d n x y z = false := by simp [halves,el]
        change Run _ _ _ (ret (if halves e d n x y z then true else _),s)
        rw [f,if_neg (by decide : ¬ false = true)]
        exact Run.cons (finish (u true) (k true) _) rfl b
      | true =>
        refine Run.cons (finish (u true) (k true) _) rfl (r.thenRun ?_)
        cases er : midpoint e d (n-n/2) z y with
        | false =>
          have f : halves e d n x y z = false := by simp [halves,el,er]
          change Run _ _ _ (ret (if halves e d n x y z then true else _),s)
          rw [f,if_neg (by decide : ¬ false = true)]
          exact Run.cons (finish (u false) (k false) _) rfl b
        | true =>
          have f : halves e d n x y z = true := by simp [halves,el,er]
          change Run _ _ _ (ret (if halves e d n x y z then true else _),s)
          rw [if_pos f]
          exact Run.cons (finish (u false) (k false) _) rfl (Run.skip (finish h hl _))

theorem correct (e : Graph v) (m D d : ℕ) : Correct e m D d := by
  induction d with
  | zero =>
    intro n x y s hn hs h
    have hl : s.length ≤ D := by omega
    refine Run.cons ⟨hl,h,Nat.zero_le _,hn⟩ rfl ?_
    exact Run.skip (finish h hl _)
  | succ d ih =>
    intro n x y s hn hs h
    refine Run.cons ⟨show s.length ≤ D by omega,h,by omega,hn⟩ rfl ?_
    exact loop_correct h hn hs ih x y v le_rfl

theorem space (e : Graph v) (m : ℕ) (x y : Fin v) :
    Run (step e) (Fits (Nat.clog 2 m) m) (call (Nat.clog 2 m) m x y,[])
      (ret (bounded e m x y),[]) :=
  correct e m _ _ m x y [] le_rfl (by simp) (by intro t h; simp at h)

end Search
end WilliamsSSE.Paper
