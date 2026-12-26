import Paper.LocalBits

/-! # Polynomial bounds on the address size of a vertex or edge and on search depth -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}
variable {a b r t c : ℕ}

theorem link_count (w : Option (Fin s) → ℤ) (d n N : ℕ) :
    (links w d n N).length ≤ 4 * (raw s n N).length := by
  have f (δ : ℕ) := List.length_filter_le (test w δ) (raw s n N)
  simp only [links,directs,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,List.length_nil]
  have p := f 1
  have q := f d
  omega

theorem edge_size (w : Option (Fin s) → ℤ) (d n : ℕ) (h : Forms.Fits N a) :
    Forms.Fits (links w d n N).length (2+edgeBits s n a) := by
  have p := tuple_bound_bits s n h
  have q := label_bound_bits n h
  apply le_trans (link_count ..)
  rw [raw_count]
  exact (show Forms.Fits 4 2 by unfold Forms.Fits;decide).mul (p.mul (p.mul (q.mul q)))

theorem Adj.bounds (h : Adj w d N X Y P Q) : Vertex N X ∧ Vertex N Y := by
  rcases h with ⟨_,_,_,h,_⟩|⟨_,_,_,h,_⟩
  · exact ⟨h.src,h.dst⟩
  · exact ⟨h.dst,h.src⟩

theorem depth_bound (w : Option (Fin s) → ℤ) (d : ℕ) (p : Vertex N X) :
    (vertices (links w d n N) X).card ≤ (tuples s n N).length := by
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro Y h
  rw [vertices,List.mem_toFinset,List.mem_cons] at h
  rw [List.mem_toFinset,tuples_mem]
  rcases h with rfl | h
  · exact p
  obtain ⟨e,r,rfl⟩ := List.mem_map.mp h
  exact (links_mem.mp r).bounds.2

theorem total_bits (w : Option (Fin s) → ℤ) (n : ℕ)
    (u : Forms.Fits g c) (v : Forms.Fits d a) (t : Forms.Fits H b) :
    Forms.Fits (tuples s n (total n (limit s n g) d H)).length
      (tupleBits s n (totalBits s n a b c)) ∧
    Forms.Fits (links w d n (total n (limit s n g) d H)).length
      (2+edgeBits s n (totalBits s n a b c)) :=
  ⟨tuple_bound_bits _ _ (total_size s n u v t),edge_size _ _ _ (total_size s n u v t)⟩

end WilliamsSSE.Paper.Local
