import Paper.WindowCatalogue

/-! # A common numbering of windows on the two sides -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Windows
open Williams Williams.Restriction Williams.Restriction.Windows
open scoped Classical

variable {α : Type} {ok : α → α → Prop} {start finish : α → Prop}
  {word : ℕ → ℕ → α} {D U E V : List ℕ} {m n s H d i j : ℕ}

def expand (a : α) (f : Fin n → α) (i : ℕ) := if h : i<n then f ⟨i,h⟩ else a

theorem keys [Fintype α] [Nonempty α] (n m : ℕ) :
    ∃ (left : (Fin n → α) ↪ ℕ) (right : (Fin m → α) ↪ ℕ)
      (word : ℕ → ℕ → α),
      (∀ f (i : Fin n), word (left f) i.val = f i) ∧
      (∀ g (j : Fin m), word (right g) j.val = g j) ∧
      ∀ f g, left f ≠ right g := by
  let T := (Fin n → α) ⊕ (Fin m → α)
  let a := Classical.choice (inferInstance : Nonempty α)
  let e : T ↪ ℕ :=
    (Fintype.equivFin T).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  let L : (Fin n → α) ↪ ℕ :=
    ⟨fun f => e (.inl f),fun _ _ h => Sum.inl.inj (e.injective h)⟩
  let R : (Fin m → α) ↪ ℕ :=
    ⟨fun f => e (.inr f),fun _ _ h => Sum.inr.inj (e.injective h)⟩
  let pick := Function.invFun e
  let word := fun i => Sum.elim (expand (n:=n) a) (expand (n:=m) a) (pick i)
  have u : Function.LeftInverse pick e := Function.leftInverse_invFun e.injective
  refine ⟨L,R,word,?_,?_,?_⟩
  · intro f i
    change Sum.elim (expand (n:=n) a) (expand (n:=m) a) (pick (e (Sum.inl f))) i.val = _
    rw [u (Sum.inl f)]
    exact dif_pos i.isLt
  · intro f i
    change Sum.elim (expand (n:=n) a) (expand (n:=m) a) (pick (e (Sum.inr f))) i.val = _
    rw [u (Sum.inr f)]
    exact dif_pos i.isLt
  intro f g h
  cases (show Sum.inl f = (Sum.inr g : T) from e.injective h)

theorem names [Fintype α] [Nonempty α] (ok : α → α → Prop) (start finish : α → Prop)
    (hn : 0 < n) (hm : 0 < m) (H : ℕ) :
    ∃ word D U E V, ((D ++ U) ++ (E ++ V)).Nodup ∧
      Catalogue ok start n H word D U ∧ Catalogue ok finish m H word E V := by
  obtain ⟨l,r,w,x,y,t⟩ := keys (α:=α) n m
  obtain ⟨D,U,d,h,c⟩ := catalogue ok start hn H w l x
  obtain ⟨E,V,e,g,b⟩ := catalogue ok finish hm H w r y
  refine ⟨w,D,U,E,V,List.nodup_append'.mpr ⟨d,e,?_⟩,c,b⟩
  intro i hi hj
  obtain ⟨f,p⟩ := h i hi
  obtain ⟨z,q⟩ := g i hj
  exact t f z (p.trans q.symm)

end WilliamsSSE.Paper.Windows
end
