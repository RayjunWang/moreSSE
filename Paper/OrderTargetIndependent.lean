import Paper.OrderLiftCodes

/-! # A single computable output list that works for all finite groups -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module Matrix
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →ₐ[ℚ] F} {h s n m r d B H : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
  {o : Basis (Fin s) ℚ E} {c : Basis (Fin n) ℚ F} {I : Ideal E}

theorem enc_mem {x : (ringAt a)ˣ} {T : List (ringAt a)ˣ} :
    enc o x ∈ T.map (enc o) ↔ x ∈ T := by
  constructor
  · intro h
    obtain ⟨y,t,g⟩ := List.mem_map.mp h
    exact enc_inj a o g ▸ t
  exact List.mem_map_of_mem

theorem finite_spec (a : Central Λ z) (b : Central Ω (π z))
    (w : Reduction Λ Ω π.toRingHom z h)
    (u : Forms.Integral Λ.toAddSubgroup o) (p : Forms.Integral Ω.toAddSubgroup c)
    (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (l : Layers (samples (whole a) o I B) I h)
    {J : F →ₗ[ℚ] E} (j : Section Λ Ω π J) {y : E} (e : z*y=1)
    (L : List (ringAt b)ˣ) (g : Generates L) :
    ∃ T : List (ringAt a)ˣ, AllImages T ∧ T.map (enc o) =
      finiteCodes B (vec o 1) (lin o c π.toLinearMap) (left o y)
        (lin c o J) (left c (π z)) (L.map (enc c)) := by
  let V := finiteCodes B (vec o 1) (lin o c π.toLinearMap) (left o y)
        (lin c o J) (left c (π z)) (L.map (enc c))
  have a₁ (x) (p₁ : x ∈ V) : ∃ v : (ringAt a)ˣ, enc o v=x := by
    rcases List.mem_append.mp p₁ with t|t
    · exact sample_unit u w a t
    obtain ⟨r,r₁,rfl⟩ := List.mem_map.mp t
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp r₁
    obtain ⟨t,_,f⟩ := lift_code a b w p j o e v
    exact ⟨t,f⟩
  obtain ⟨T,t⟩ := prelist (enc (a:=a) o) V a₁
  refine ⟨T,together u w i nil l T ?_ g ?_,t⟩
  · intro x hx
    rw [← enc_mem (o:=o),t]
    exact List.mem_append.mpr (.inl (of_sample u i c x hx))
  intro v hv
  obtain ⟨k,f,r⟩ := lift_code a b w p j o e v
  refine List.mem_map.mpr ⟨k,?_,f⟩
  rw [← enc_mem (o:=o),t,r]
  exact List.mem_append.mpr (.inr (List.mem_map_of_mem (List.mem_map_of_mem hv)))

end WilliamsSSE.Paper.OrderLocalization
end
