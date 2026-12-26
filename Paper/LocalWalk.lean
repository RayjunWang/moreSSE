import Paper.LocalFrame

/-! # From paths returned by the algorithm to bounded products on rational spaces -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}
open WilliamsSSE.Paper.Pivot
variable {a b t k m : ℕ} {A B : Forms.Square n}

theorem walk (u : Forms.Fits N t) (v : Forms.Fits d t) (x : Vertex N X)
    (h : Routes.Walk (links w d n N) m X Y P Q) :
    Vertex N Y ∧ ∃ f : (Mat n)ˣ, (f:Mat n)=P ∧ (↑f⁻¹:Mat n)=Q ∧
      Frames.Through t m (uniform X) (uniform Y) f := by
  induction h with
  | idle => exact ⟨x,1,rfl,by rw [inv_one];rfl,.idle (uniform_small u x)⟩
  | atom p => exact ⟨(links_mem.mp p).bounds.2,(links_mem.mp p).frame u v⟩
  | join _ _ i j =>
    obtain ⟨a,f,rfl,rfl,p⟩ := i x
    obtain ⟨b,g,rfl,rfl,q⟩ := j a
    exact ⟨b,f*g,rfl,by rw [_root_.mul_inv_rev];rfl,p.join q⟩

theorem chosen (u : Forms.Fits N t) (v : Forms.Fits d t) (x : Vertex N X)
    (h : route (links w d n N) X Y = some (P,Q)) :
    ∃ m ≤ (tuples s n N).length, ∃ f : (Mat n)ˣ, (f:Mat n)=P ∧ (↑f⁻¹:Mat n)=Q ∧
      Frames.Through t m (uniform X) (uniform Y) f := by
  obtain ⟨m,b,q⟩ := Routes.length h
  exact ⟨m,b.trans (depth_bound _ _ x),(walk u v x q).2⟩

theorem generator (u : Forms.Fits N t) (v : Forms.Fits d t) (x : Vertex N X)
    (h : P ∈ generators (links w d n N) X) :
    ∃ m ≤ 2*(tuples s n N).length+1, ∃ f : (Mat n)ˣ, (f:Mat n)=P ∧
      Frames.Through t m (uniform X) (uniform X) f := by
  obtain ⟨Q,m,b,q⟩ := Routes.closed (reversible ..) h
  obtain ⟨_,f,rfl,_,p⟩ := walk u v x q
  have y := depth_bound w d x
  exact ⟨m,by omega,f,rfl,p⟩

end WilliamsSSE.Paper.Local
end
