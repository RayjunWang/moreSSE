import Paper.FormsBits

/-! # Explicit graph size and search depth -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Forms
open Matrix WilliamsSSE.Paper.Routes
variable {α β : Type} {s n N H K g : ℕ}
  {X Y Z : Tuple (Option (Fin s)) n} {A U : Square n}
variable {x y a b r t : ℕ}

theorem raw_count (s n N : ℕ) :
    (raw s n N).length = (tuples s n N).length * ((tuples s n N).length *
      ((squares n N).length * (squares n N).length)) := by
  apply length_flat
  intro X
  apply length_flat
  intro Y
  apply length_flat
  intro A
  exact List.length_map _

theorem edge_bound_bits (s n : ℕ) (h : Fits N a) :
    Fits (links s n N).length (edgeBits s n a) := by
  have p := tuple_bound_bits s n h
  have q := label_bound_bits n h
  unfold Fits links
  apply le_trans (List.length_filter_le _ _)
  rw [raw_count]
  exact p.mul (p.mul (q.mul q))

theorem depth_bound (p : Vertex N X) : (vertices (links s n N) X).card ≤
    (tuples s n N).length := by
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro Y h
  rw [vertices,List.mem_toFinset,List.mem_cons] at h
  rw [List.mem_toFinset,tuples_mem]
  rcases h with rfl | h
  · exact p
  obtain ⟨e,r,rfl⟩ := List.mem_map.mp h
  exact (links_mem.mp r).dst

theorem total_bits (s n : ℕ) (u : Fits g a) (v : Fits H b) :
    Fits (tuples s n (box s n g H)).length (tupleBits s n (boxBits s n a b)) ∧
    Fits (links s n (box s n g H)).length (edgeBits s n (boxBits s n a b)) :=
  ⟨tuple_bound_bits _ _ (box_bits _ _ u v),edge_bound_bits _ _ (box_bits _ _ u v)⟩

end WilliamsSSE.Paper.Forms
