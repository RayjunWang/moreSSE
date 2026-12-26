import Paper.OrderDeviations

/-! # The first part of the output list is exactly the integral kernel sample -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module Matrix
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →ₐ[ℚ] F} {h s n m r d B H : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
  {o : Basis (Fin s) ℚ E} {c : Basis (Fin n) ℚ F} {I : Ideal E}

theorem of_sample (u : Forms.Integral Λ.toAddSubgroup o)
    (i : ∀ x, x ∈ I ↔ π x=0) (c : Basis (Fin n) ℚ F)
    (v : Loop (whole a)) (q : v ∈ samples (whole a) o I B) :
    enc o (readUnit a v) ∈ (deviations B (lin o c π.toLinearMap)).map (vec o 1 + ·) := by
  have p := (deviation_iff (c:=c) u (dev v) (π:=π) (B:=B)).mpr ⟨(i _).mp q.1,q.2⟩
  refine List.mem_map.mpr ⟨_,p,?_⟩
  change vec o 1 + vec o (v.val.forward-1)=vec o v.val.forward
  rw [← vec_add,add_sub_cancel]

theorem sample_unit (u : Forms.Integral Λ.toAddSubgroup o)
    (w : Reduction Λ Ω π.toRingHom z h) (a : Central Λ z)
    {y : Vec s} (p : y ∈ (deviations B (lin o c π.toLinearMap)).map (vec o 1 + ·)) :
    ∃ v : (ringAt a)ˣ, enc o v=y := by
  obtain ⟨x,t,rfl⟩ := List.mem_map.mp p
  obtain ⟨k,rfl⟩ := (show Function.Surjective (vec o) from o.equivFun.surjective) x
  obtain ⟨d,g,_⟩ := (deviation_iff u k).mp t
  obtain ⟨v,r,_⟩ := w.principal (whole a) (x:=k) ⟨one_mul _,mul_one _⟩ d (At.integral g)
  refine ⟨readUnit a v,?_⟩
  change vec o v.val.forward=_
  change v.val.forward-1=k at r
  rw [← r,← vec_add,add_sub_cancel]

end WilliamsSSE.Paper.OrderLocalization
end
