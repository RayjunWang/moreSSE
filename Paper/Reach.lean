import Paper.Space
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Data.List.FinRange

/-!
# Implicit finite graphs

Paths admit a stay at any vertex. A certificate with a given bound is
split at any requested position. A shortest certificate has no repetition.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Search
variable {V : Type*} {g : V → V → Prop} {x y z : V} {m n : ℕ}

def Next (g : V → V → Prop) (x y : V) := x = y ∨ g x y

def Path (g : V → V → Prop) (m : ℕ) (x y : V) :=
  ∃ a : ℕ → V, a 0 = x ∧ a m = y ∧ ∀ i, i < m → Next g (a i) (a (i+1))

theorem idle (g : V → V → Prop) (m : ℕ) (x : V) : Path g m x x :=
  ⟨fun _ => x,rfl,rfl,fun _ _ => .inl rfl⟩

theorem zero : Path g 0 x y ↔ x = y := by
  constructor
  · rintro ⟨a,rfl,rfl,_⟩
    rfl
  · rintro rfl
    exact idle _ _ _

theorem one : Path g 1 x y ↔ Next g x y := by
  constructor
  · rintro ⟨a,rfl,rfl,w⟩
    exact w 0 (by decide)
  · intro h
    refine ⟨fun i => if i=0 then x else y,rfl,rfl,?_⟩
    intro i hi
    obtain rfl : i=0 := by omega
    exact h

theorem Path.split (p : Path g (m+n) x y) :
    ∃ z, Path g m x z ∧ Path g n z y := by
  obtain ⟨a,rfl,rfl,h⟩ := p
  refine ⟨a m,⟨a,rfl,rfl,fun i hi => h i (by omega)⟩,
    fun i => a (m+i),rfl,rfl,fun i hi => h (m+i) (by omega)⟩

theorem Path.join (p : Path g m x z) (q : Path g n z y) : Path g (m+n) x y := by
  obtain ⟨a,rfl,rfl,h⟩ := p
  obtain ⟨b,hb,rfl,k⟩ := q
  refine ⟨fun i => if i < m then a i else b (i-m),?_,?_,?_⟩
  · by_cases t : 0<m
    · exact if_pos t
    · have e : m = 0 := by omega
      subst m
      exact hb
  · simp
  · intro i hi
    dsimp only
    by_cases t : i < m
    · rw [if_pos t]
      by_cases s : i+1 < m
      · rw [if_pos s]
        exact h _ t
      · have e : i+1=m := by omega
        rw [if_neg s,e,Nat.sub_self,hb,← e]
        exact h _ t
    · rw [if_neg t,if_neg (show ¬i+1<m by omega),show i+1-m=i-m+1 by omega]
      exact k _ (by omega)

theorem Path.mono (p : Path g m x y) (h : m ≤ n) : Path g n x y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact p.join (idle _ _ _)

theorem Path.walk (p : Path g m x y) : Relation.ReflTransGen g x y := by
  induction m generalizing y with
  | zero => rw [zero] at p; rw [p]
  | succ m ih =>
    obtain ⟨z,q,k⟩ := Path.split (m:=m) (n:=1) p
    rcases one.mp k with rfl | h
    · exact ih q
    · exact (ih q).tail h

theorem walk_iff : Relation.ReflTransGen g x y ↔ ∃ n, Path g n x y := by
  constructor
  · intro p
    induction p with
    | refl => exact ⟨0,idle _ _ _⟩
    | tail _ h ih =>
      obtain ⟨m,q⟩ := ih
      exact ⟨m+1,q.join (one.mpr (.inr h))⟩
  · rintro ⟨m,p⟩
    exact p.walk

theorem shorter (a : ℕ → V) (h : ∀ i, i < m → Next g (a i) (a (i+1)))
    {i j : ℕ} (hi : i < j) (hj : j ≤ m) (e : a i = a j) :
    ∃ n, n < m ∧ Path g n (a 0) (a m) := by
  have p : Path g i (a 0) (a i) := ⟨a,rfl,rfl,fun k hk => h k (by omega)⟩
  have q : Path g (m-j) (a j) (a m) :=
    ⟨fun k => a (j+k),rfl,congrArg a (by omega),fun k hk => h (j+k) (by omega)⟩
  rw [e] at p
  exact ⟨i+(m-j),by omega,p.join q⟩

theorem minimal [Fintype V] (p : Path g m x y)
    (h : ∀ k, k < m → ¬ Path g k x y) : m < Fintype.card V := by
  obtain ⟨a,rfl,rfl,u⟩ := p
  have f : Function.Injective (fun i : Fin (m+1) => a i.val) := by
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with q|q|q
    · obtain ⟨k,l,v⟩ := shorter a u q (by omega) e
      exact (h k l v).elim
    · exact q
    · obtain ⟨k,l,v⟩ := shorter a u q (by omega) e.symm
      exact (h k l v).elim
  have c := Fintype.card_le_of_injective _ f
  rwa [Fintype.card_fin] at c

theorem finite [Fintype V] (n : ℕ) (hn : Fintype.card V ≤ n+1) :
    Relation.ReflTransGen g x y ↔ Path g n x y := by
  classical
  refine ⟨fun w => ?_,Path.walk⟩
  have h := walk_iff.mp w
  have p := Nat.find_spec h
  have v := minimal p (fun _ => Nat.find_min h)
  exact p.mono (by omega)

end WilliamsSSE.Paper.Search
