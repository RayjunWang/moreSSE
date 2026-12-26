import Paper.FormsBounds

/-! # A bounded graph of integral representation matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}
variable {d e : Basis (Fin n) ℚ V} {A U : Matrix (Fin n) (Fin n) ℤ}
  {F G : Endo V}
open Matrix
variable {N K : ℕ} {c : Gauge V}

abbrev Tuple (ι : Type) (n : ℕ) := ι → Square n
def Vertex (N : ℕ) (X : Tuple ι n) := ∀ i, Within N (X i)

structure Arrow (X Y : Tuple ι n) (A B : Square n) : Prop where
  left : A*B=1
  right : B*A=1
  law : ∀ i, X i*A=A*Y i

structure Edge (N : ℕ) (X Y : Tuple ι n) (A B : Square n) : Prop extends Arrow X Y A B where
  src : Vertex N X
  dst : Vertex N Y
  small : Within N A
  back : Within N B

inductive Walk (N : ℕ) : Tuple ι n → Tuple ι n → Square n → Square n → Prop where
  | sing {X Y : Tuple ι n} {A B : Square n} (e : Edge N X Y A B) : Walk N X Y A B
  | join {X Y Z : Tuple ι n} {A B U V : Square n}
      (a : Walk N X Y A B) (b : Walk N Y Z U V) : Walk N X Z (A*U) (V*B)

theorem near (h : Model L T) (r : Regular L T C a) (s : Regular L T C c)
    (u : C ≤ N) (p : 2 ≤ (N:ℚ)) (f : Gauge.Near 2 a c)
    (x : chosen L N a b) (y : chosen L N c d) :
    Edge (cap n N) (tuple T b) (tuple T d) (table b d 1) (table d b 1) :=
  ⟨⟨inverse x.1 y.1,inverse y.1 x.1,equation h x.1 y.1⟩,
    tuple_bound h r u x.1 x.2,tuple_bound h s u y.1 y.2,
    edge_bound r p f x.1 y.1 x.2 y.2,edge_bound s p f.symm y.1 x.1 y.2 x.2⟩

theorem along [FiniteDimensional ℚ V] (q : finrank ℚ V = n) (h : Model L T)
    (u : C ≤ N) (p : 2 ≤ (N:ℚ)) (w : n*H ≤ N)
    (t : Path (Short L T C (H:ℚ)) (Gauge.Near 2) a c)
    (x : chosen L N a b) (y : chosen L N c d) :
    Walk (cap n N) (tuple T b) (tuple T d) (table b d 1) (table d b 1) := by
  induction t generalizing b d with
  | pair r s e => exact .sing (near h r.1 s.1 u p e x y)
  | join l r ih it =>
    obtain ⟨f,z⟩ := choose q h l.ends.2 w
    have g := (ih x z).join (it z y)
    rw [multiply x.1 z.1 y.1 (identity _) (identity _),
        multiply y.1 z.1 x.1 (identity _) (identity _),one_mul] at g
    exact g

end WilliamsSSE.Paper.Forms
end
