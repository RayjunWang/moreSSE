import Paper.FormsLinks

/-! # Isomorphism with witnesses, generators, and a bound on the number of classes -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Forms
open Matrix WilliamsSSE.Paper.Routes
variable {α β : Type} {s n N H K g : ℕ}
  {X Y Z : Tuple (Option (Fin s)) n} {A U : Square n}

def entriesBound (X : Tuple (Option (Fin s)) n) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => Finset.univ.sup fun k => (X i j k).natAbs

def inputHeight (X Y : Tuple (Option (Fin s)) n) := max 2 (max (entriesBound X) (entriesBound Y))

theorem within (X : Tuple (Option (Fin s)) n) (u : entriesBound X ≤ H) : Vertex H X := by
  intro i j k
  have t : (X i j k).natAbs ≤ H :=
    (Finset.le_sup (f:=fun k => (X i j k).natAbs) (Finset.mem_univ k)).trans
      ((Finset.le_sup (f:=fun j => Finset.univ.sup fun k => (X i j k).natAbs)
        (Finset.mem_univ j)).trans ((Finset.le_sup (f:=fun i => Finset.univ.sup fun j =>
          Finset.univ.sup fun k => (X i j k).natAbs) (Finset.mem_univ i)).trans u))
  rw [← Int.natCast_natAbs]
  exact_mod_cast t

theorem inputHeight_size (X Y : Tuple (Option (Fin s)) n) :
    2 ≤ inputHeight X Y ∧ Vertex (inputHeight X Y) X ∧ Vertex (inputHeight X Y) Y :=
  ⟨le_max_left ..,within _ ((le_max_left ..).trans (le_max_right ..)),
    within _ ((le_max_right ..).trans (le_max_right ..))⟩

def findIso (g : ℕ) (X Y : Tuple (Option (Fin s)) n) :=
  route (links s n (box s n g (inputHeight X Y))) X Y

def generateAut (g : ℕ) (X : Tuple (Option (Fin s)) n) :=
  generators (links s n (box s n g (inputHeight X X))) X

def Isomorphic (X Y : Tuple (Option (Fin s)) n) : Prop := ∃ A U, Arrow X Y A U

theorem witness (h : findIso g X Y = some (A,U)) : Arrow X Y A U := arrow (sound h)

theorem isomorphism (p : Covered (limit s n g) X) :
    (∃ a, findIso g X Y = some a) ↔ Isomorphic X Y := by
  obtain ⟨u,v,w⟩ := inputHeight_size X Y
  exact ⟨fun ⟨a,h⟩ => ⟨_,_,arrow (sound h)⟩,fun ⟨_,_,h⟩ =>
    complete (trail ((p.2 u v w).mp h))⟩

theorem automorphisms (p : Covered (limit s n g) X) :
    A ∈ Submonoid.closure {B | B ∈ generateAut g X} ↔ ∃ U, Arrow X X A U := by
  obtain ⟨u,v,w⟩ := inputHeight_size X X
  change A ∈ generated (links s n (box s n g (inputHeight X X))) X ↔ _
  rw [Routes.span (reversible ..)]
  exact ⟨fun ⟨U,h⟩ => ⟨U,arrow h⟩,fun ⟨U,h⟩ => ⟨U,trail ((p.2 u v w).mp h)⟩⟩

theorem classes (f : α → Tuple (Option (Fin s)) n) (p : ∀ i, Covered K (f i))
    (q : ∀ i j, Isomorphic (f i) (f j) → i=j) :
    Finite α ∧ Nat.card α ≤ (2*transition n K 2+1)^(n*n*(s+1)) := by
  choose Y A U h t using fun i => (p i).1
  let S := (tuples s n (transition n K 2)).toFinset
  let r (i : α) : ↥S := ⟨Y i,List.mem_toFinset.mpr (tuples_mem.mpr (h i))⟩
  have x : Function.Injective r := by
    intro i j e
    have y : Y i = Y j := congrArg Subtype.val e
    have k := t i
    rw [y] at k
    exact q i j ⟨_,_,k.trans (t j).symm⟩
  let u := Finite.of_injective r x
  refine ⟨u,(Nat.card_le_card_of_injective r x).trans ?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,← tuples_size]
  exact List.toFinset_card_le _

end WilliamsSSE.Paper.Forms
