import Paper.LocalTest

/-! # Reading localized isomorphisms along the list of edges -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}

def links (w : Option (Fin s) → ℤ) (d n N : ℕ) :=
  directs w d n N ++ (directs w d n N).map Link.flip

theorem links_mem {e : Step s n} : e ∈ links w d n N ↔
    Adj w d N e.src e.dst e.go e.back := by
  rw [links,List.mem_append,List.mem_map,directs_mem,Adj]
  exact or_congr Iff.rfl ⟨by rintro ⟨u,p,rfl⟩;exact directs_mem.mp p,
    fun h => ⟨e.flip,directs_mem.mpr h,rfl⟩⟩

theorem reversible (w : Option (Fin s) → ℤ) (d n N : ℕ) : TwoWay (links w d n N) :=
  ⟨fun _ u => links_mem.mpr (Or.symm (links_mem.mp u)),fun _ u => (links_mem.mp u).iso.left⟩

theorem trail (h : Travel w d N X Y P Q) : Trail (links w d n N) X Y P Q := by
  induction h with
  | @edge X Y A B p => exact .atom (e:=⟨X,Y,A,B⟩) (links_mem.mpr p)
  | join _ _ i j => exact i.join j

theorem read (h : Trail (links w d n N) X Y P Q) : Iso w X Y P Q := by
  induction h with
  | idle =>
    have t : Whole (1:Mat n) := ⟨1,map_one _⟩
    exact ⟨⟨one_mul _,one_mul _,fun _ => by rw [one_mul,mul_one]⟩,whole t _ _,whole t _ _⟩
  | atom p => exact (links_mem.mp p).iso
  | join _ _ i j => exact i.trans j

end WilliamsSSE.Paper.Local
