import Paper.LocalStable

/-! # Refinement with one denominator, without any prime search -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}

def Into (S : Endo V) (L M : AddSubgroup V) := ∀ x ∈ L, S x ∈ M

inductive Descent (T : ι → Endo V) (S : Endo V) (d : ℕ) :
    AddSubgroup V → AddSubgroup V → Prop where
  | same (L : AddSubgroup V) : Descent T S d L L
  | step {L M : AddSubgroup V} (u : M ≤ L) (v : Stable T M) (y : Contains d L M)
      (z : Into S L M) : Descent T S d L M
  | trans {L M J : AddSubgroup V} (p : Descent T S d L M) (q : Descent T S d M J) :
      Descent T S d L J

theorem Descent.nice (p : Descent T S d L M) (z : 0 < d) (l : Nice L T C) : Nice M T C := by
  induction p with
  | same => exact l
  | step u v y _ => exact inherited l u v z y
  | trans _ _ i j => exact j (i l)

def middle (L M : AddSubgroup V) (F : Endo V) := L ⊓ M.comap F.toAddMonoidHom

theorem middle_stable (l : Stable T L) (m : Stable T M) {F : Endo V}
    (e : ∀ i x, F (T i x) = T i (F x)) : Stable T (middle L M F) := by
  intro i x h
  refine ⟨l i x h.1,?_⟩
  change F (T i x) ∈ M
  rw [e]
  exact m i _ h.2

theorem nsmul (M : AddSubgroup V) (k : ℕ) {x : V} (h : x ∈ M) : (k:ℚ) • x ∈ M := by
  rw [Nat.cast_smul_eq_nsmul]
  exact M.nsmul_mem h k

theorem scalar_descent (l : Stable T L) (m : Stable T M) (u : M ≤ L)
    (s : Into S L M) (a : Contains (d^k) L M) : Descent T S d L M := by
  induction k generalizing L with
  | zero =>
    have w : L ≤ M := by
      intro x h
      simpa using a x h
    rw [le_antisymm w u]
    exact .same _
  | succ k ih =>
    let c : ℚ := (d^k:ℕ)
    let P := middle L M (c • (1:Endo V))
    have t : Stable T P := middle_stable l m (by intros; simp)
    have p : P ≤ L := inf_le_left
    have e : M ≤ P := fun x y => ⟨u y,nsmul M (d^k) y⟩
    have y : Contains d L P := by
      intro x h
      refine ⟨nsmul L d h,?_⟩
      change c • (d:ℚ) • x ∈ M
      rw [smul_smul]
      simpa only [pow_succ,Nat.cast_mul,c] using a x h
    have h := Descent.step p t y (S:=S) (fun x z => e (s x z))
    exact h.trans (ih t e (fun x z => s x (p z)) (fun _ z => z.2))

theorem time_descent [Fintype ι] (q : Timer T S w d) (l : Stable T L)
    (m : Stable T M) (u : M ≤ L) (s : Into (S^k) L M) : Descent T S d L M := by
  induction k generalizing L with
  | zero =>
    have w : L ≤ M := by
      intro x h
      simpa using s x h
    rw [le_antisymm w u]
    exact .same _
  | succ k ih =>
    let P := middle L M (S^k)
    have t : Stable T P := middle_stable l m (q.power k)
    have p : P ≤ L := inf_le_left
    have sm (i : ℕ) : Keeps M (S^i) := by
      induction i with
      | zero => rw [pow_zero];exact identity _
      | succ i g =>
        rw [pow_succ']
        exact fun x h => q.keeps m _ (g x h)
    have e : M ≤ P := fun x y => ⟨u y,sm _ x y⟩
    have r : Into S L P := by
      intro x h
      refine ⟨q.keeps l x h,?_⟩
      exact (show (S^k) (S x) ∈ M by simpa only [pow_succ,Module.End.mul_apply] using s x h)
    obtain ⟨j,y⟩ := q.reset
    have b : Contains (d^j) L P := by
      intro x h
      obtain ⟨a,i,v⟩ := y _ l _ h
      exact v ▸ r a i
    exact (scalar_descent l t p r b).trans (ih t e (fun _ z => z.2))

end WilliamsSSE.Paper.Local
end
