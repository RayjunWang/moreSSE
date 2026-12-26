import Paper.BilateralTrim

/-!
# Mutually inverse one-block codes on trimmed graphs
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

theorem Full.alphabet (g : Full G) {C : Code G H} (h : C.Reads 0 0) :
    ∃ f : G.V → H.V, (∀ (x : G.X) (i : ℤ), f (x.val i) = (C.e x).val i) ∧
      ∀ a b, G.edge a b → H.edge (f a) (f b) := by
  have copies := g
  choose u hu using copies
  let f (a : G.V) := (C.e (u a)).val 0
  have hf (x : G.X) (i : ℤ) : f (x.val i) = (C.e x).val i := by
    have k := h (u (x.val i)) (shift x i)
      (zero_window ((hu _).trans (shift_at x i).symm))
    rwa [C.time, shift_at] at k
  refine ⟨f,hf,?_⟩
  intro a b hab
  obtain ⟨x,rfl,rfl⟩ := g.pair hab
  rw [hf, hf]
  simpa only [zero_add] using (C.e x).property 0

theorem LocalPair.sse_full (e : LocalPair G H) (g : Full G) (h : Full H) :
    Williams.Subdivision.SSE G.M H.M := by
  obtain ⟨C,p,q⟩ := e
  obtain ⟨u,hu,eu⟩ := g.alphabet p
  obtain ⟨v,hv,ev⟩ := h.alphabet q
  have l : Function.LeftInverse v u := by
    intro a
    obtain ⟨x,rfl⟩ := g a
    rw [hu,hv]
    exact congrArg (fun t : G.X => t.val 0) (C.e.symm_apply_apply x)
  have r : Function.RightInverse v u := by
    intro a
    obtain ⟨x,rfl⟩ := h a
    rw [hv,hu]
    exact congrArg (fun t : H.X => t.val 0) (C.e.apply_symm_apply x)
  apply relabel (G := G) (H := H) ⟨u,v,l,r⟩
  intro a b
  exact ⟨eu a b,fun t => by simpa only [l a, l b] using ev (u a) (u b) t⟩

theorem LocalPair.sse (e : LocalPair G H) : Williams.Subdivision.SSE G.M H.M := by
  obtain ⟨J,r,p,g⟩ := trim G
  obtain ⟨K,s,q,h⟩ := trim H
  exact r.join ((((p.symm.trans e).trans q).sse_full g h).join s.rev)

theorem BlockEquivalent.sse (e : BlockEquivalent G H) :
    Williams.Subdivision.SSE G.M H.M := by
  obtain ⟨J,K,r,s,q⟩ := reduce e
  exact r.join (q.sse.join s.rev)

end WilliamsSSE.Paper.Conjugacy
end
