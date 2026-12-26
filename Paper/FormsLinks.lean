import Paper.FormsList

/-! # Enumerating and testing every edge by integer arithmetic -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Forms
open Matrix WilliamsSSE.Paper.Routes
variable {α β : Type} {s n N H K g : ℕ}
  {X Y Z : Tuple (Option (Fin s)) n} {A U : Square n}

abbrev Labeled (s n : ℕ) := Link (Tuple (Option (Fin s)) n) (Square n)

def raw (s n N : ℕ) : List (Labeled s n) :=
  (tuples s n N).flatMap fun X => (tuples s n N).flatMap fun Y =>
    (squares n N).flatMap fun A => (squares n N).map fun U => ⟨X,Y,A,U⟩

def check (e : Labeled s n) : Bool :=
  decide (e.go * e.back = 1 ∧ e.back * e.go = 1 ∧ ∀ i, e.src i * e.go = e.go * e.dst i)

def links (s n N : ℕ) := (raw s n N).filter check

variable {e : Labeled s n}

theorem check_iff : check e = true ↔ Arrow e.src e.dst e.go e.back := by
  rw [check,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem raw_mem : e ∈ raw s n N ↔
    Vertex N e.src ∧ Vertex N e.dst ∧ Within N e.go ∧ Within N e.back := by
  simp only [raw,List.mem_flatMap,List.mem_map,tuples_mem,squares_mem]
  exact ⟨fun ⟨_,a,_,b,_,c,_,d,rfl⟩ => ⟨a,b,c,d⟩,
    fun ⟨a,b,c,d⟩ => ⟨_,a,_,b,_,c,_,d,rfl⟩⟩

theorem links_mem : e ∈ links s n N ↔ Edge N e.src e.dst e.go e.back := by
  rw [links,List.mem_filter,raw_mem,check_iff]
  exact ⟨fun ⟨⟨a,b,c,d⟩,r⟩ => ⟨r,a,b,c,d⟩,fun ⟨r,a,b,c,d⟩ => ⟨⟨a,b,c,d⟩,r⟩⟩

theorem reversible (s n N : ℕ) : TwoWay (links s n N) :=
  ⟨fun _ u => links_mem.mpr (links_mem.mp u).symm,fun _ u => (links_mem.mp u).left⟩

theorem trail (h : Walk N X Y A U) : Trail (links s n N) X Y A U := by
  induction h with
  | @sing X Y A B p => exact .atom (e:=⟨X,Y,A,B⟩) (links_mem.mpr p)
  | join _ _ i j => exact i.join j

theorem arrow (h : Trail (links s n N) X Y A U) : Arrow X Y A U := by
  induction h with
  | idle => exact ⟨one_mul _,one_mul _,fun _ => by rw [one_mul,mul_one]⟩
  | atom p => exact (links_mem.mp p).toArrow
  | join _ _ i j => exact i.trans j

end WilliamsSSE.Paper.Forms
