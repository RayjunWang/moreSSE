import Paper.Reach
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Finset.Card

/-! # A search that records a witness and its inverse for each reached vertex -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Routes
variable {V M : Type} {x y z : V} {a b c d : M} {n : ℕ}

structure Link (V M : Type) where
  src : V
  dst : V
  go : M
  back : M

abbrev Table (V M : Type) := List (V × M × M)

variable [DecidableEq V] {t : Table V M} {p : M × M}

def look (x : V) : Table V M → Option (M × M)
  | [] => none
  | (y,q) :: tail => if x = y then some q else look x tail

theorem found (h : look x t = some p) : (x,p) ∈ t := by
  induction t with
  | nil => simp [look] at h
  | cons a l ih =>
    obtain ⟨y,q⟩ := a
    rw [look] at h
    split at h
    · simp_all
    · exact .tail _ (ih h)

theorem listed (h : (x,p) ∈ t) : ∃ q, look x t = some q := by
  induction t with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨y,q⟩ := a
    rw [look]
    split
    · exact ⟨_,rfl⟩
    · rename_i u
      exact ih (by simpa [u] using h)

variable [Monoid M] {g : List (Link V M)} {e : Link V M}

def extend (t : Table V M) (e : Link V M) : Option (V × M × M) :=
  (look e.src t).map fun p => (e.dst,p.1*e.go,e.back*p.2)

def run (g : List (Link V M)) (x : V) : ℕ → Table V M
  | 0 => [(x,1,1)]
  | n+1 =>
    let t := run g x n
    t ++ g.filterMap (extend t)

theorem root (g : List (Link V M)) (x : V) (n : ℕ) : look x (run g x n) = some (1,1) := by
  have s : ∃ l, run g x n = (x,1,1) :: l := by
    induction n with
    | zero => exact ⟨[],rfl⟩
    | succ n ih =>
      obtain ⟨l,h⟩ := ih
      rw [run,h]
      exact ⟨_,rfl⟩
  obtain ⟨l,h⟩ := s
  simp [h,look]

inductive Trail (g : List (Link V M)) : V → V → M → M → Prop where
  | idle (x : V) : Trail g x x 1 1
  | atom {e : Link V M} : e ∈ g → Trail g e.src e.dst e.go e.back
  | join {x y z : V} {a b c d : M} :
      Trail g x y a b → Trail g y z c d → Trail g x z (a*c) (d*b)

theorem read (h : (y,a,b) ∈ run g x n) : Trail g x y a b := by
  induction n generalizing y a b with
  | zero =>
    simp [run] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact .idle _
  | succ n ih =>
    rw [run,List.mem_append] at h
    rcases h with h | h
    · exact ih h
    obtain ⟨l,u,v⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨r,s⟩,t,w⟩ := Option.map_eq_some_iff.mp v
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj w |>.imp_right Prod.mk.inj
    exact (ih (found t)).join (.atom u)

end WilliamsSSE.Paper.Routes
