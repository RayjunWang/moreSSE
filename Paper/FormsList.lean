import Paper.FormsModules
import Paper.RouteLoops
import Mathlib.Data.Fin.Tuple.Basic

/-! # Executable lists of the bounded tuples and matrix labels -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Forms
open Matrix WilliamsSSE.Paper.Routes
variable {α β : Type} {s n N H K g : ℕ}
  {X Y Z : Tuple (Option (Fin s)) n} {A U : Square n}

def rows (xs : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => xs.flatMap fun a => (rows xs n).map fun v => Fin.cons a v

theorem rows_mem (xs : List α) (v : Fin n → α) : v ∈ rows xs n ↔ ∀ i, v i ∈ xs := by
  induction n with
  | zero =>
    simp [rows,Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    simp only [rows,List.mem_flatMap,List.mem_map,ih]
    constructor
    · rintro ⟨a,u,w,h,rfl⟩ i
      cases i using Fin.cases with
      | zero => simpa using u
      | succ i => simpa using h i
    · intro h
      exact ⟨v 0,h 0,Fin.tail v,fun i => h i.succ,Fin.cons_self_tail _⟩

theorem length_flat (xs : List α) (f : α → List β) (k : ℕ) (h : ∀ a, (f a).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [h,ih,add_mul,add_comm]

theorem length_rows (xs : List α) (n : ℕ) : (rows xs n).length=xs.length^n := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,length_flat _ _ (xs.length^n) (by simp [ih]),pow_succ']

def opts (xs : List α) (s : ℕ) : List (Option (Fin s) → α) :=
  xs.flatMap fun a => (rows xs s).map fun v i => i.elim a v

theorem opts_mem (xs : List α) (v : Option (Fin s) → α) : v ∈ opts xs s ↔ ∀ i, v i ∈ xs := by
  simp only [opts,List.mem_flatMap,List.mem_map,rows_mem]
  constructor
  · rintro ⟨a,u,w,h,rfl⟩ (_|i)
    · exact u
    · exact h i
  · intro h
    exact ⟨v none,h _,fun i => v (some i),fun i => h _,funext fun i => by cases i <;> rfl⟩

def entries (N : ℕ) : List ℤ := (List.range (2*N+1)).map fun (i : ℕ) => (i:ℤ)-N

theorem entries_mem (z : ℤ) : z ∈ entries N ↔ |z| ≤ (N:ℤ) := by
  simp only [entries,List.mem_map,List.mem_range,abs_le]
  constructor
  · rintro ⟨i,t,rfl⟩
    omega
  · intro h
    exact ⟨(z+N).toNat,by omega,by omega⟩

def squares (n N : ℕ) : List (Square n) :=
  if n = 0 then [0] else (rows (rows (entries N) n) n).map Matrix.of

theorem squares_eq (n N : ℕ) :
    squares n N = (rows (rows (entries N) n) n).map Matrix.of := by
  cases n with
  | zero =>
    simp only [squares,if_true,rows,List.map_cons,List.map_nil]
    exact congrArg (fun q => [q]) (Matrix.ext fun i _ => Fin.elim0 i)
  | succ => simp only [squares,Nat.succ_ne_zero,if_false]

theorem squares_mem : A ∈ squares n N ↔ Within N A := by
  simp only [squares_eq,List.mem_map,rows_mem,entries_mem]
  exact ⟨by rintro ⟨b,h,rfl⟩;exact h,fun h => ⟨A,h,rfl⟩⟩

def tuples (s n N : ℕ) : List (Tuple (Option (Fin s)) n) := opts (squares n N) s

theorem tuples_mem : X ∈ tuples s n N ↔ Vertex N X := by
  simp only [tuples,opts_mem,squares_mem,Vertex]

theorem squares_size (n N : ℕ) : (squares n N).length=(2*N+1)^(n*n) := by
  simp [squares_eq,length_rows,entries,pow_mul]

theorem tuples_size (s n N : ℕ) : (tuples s n N).length=(2*N+1)^(n*n*(s+1)) := by
  rw [tuples,opts,length_flat _ _ ((squares n N).length^s) (by simp [length_rows])]
  rw [squares_size,pow_mul _ (n*n),pow_succ']

end WilliamsSSE.Paper.Forms
