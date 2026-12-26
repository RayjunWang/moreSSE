import Paper.CornerPieces

/-! # Concatenating the frames in the contravariant order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s m k ℓ N r : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {u v : (Local.Mat n)ˣ}
variable {S : Type} [AddCommGroup S] {τ σ : E → S}

theorem read_list {A : Fraction e e → Prop} {B : Fraction e f → Prop}
    (D : Fin (s+1) → Forms.Square n) (l : List (Frames.Aut D))
    (t : ∀ x ∈ l, ∃ p : Fraction e e, A p ∧ p.matrix b b = (↑(Frames.val D x) : Local.Mat n))
    (v : ∃ p : Fraction e f, B p ∧ p.matrix b c = (u:Local.Mat n)) :
    ∃ q, Pieces A B l.length q ∧ q.matrix b c = (↑(u*Frames.val D l.prod):Local.Mat n) := by
  suffices ∀ L : List (Frames.Aut D),
      (∀ x ∈ L, ∃ p : Fraction e e, A p ∧ p.matrix b b = (↑(Frames.val D x) : Local.Mat n)) →
      ∃ q, Pieces A B L.reverse.length q ∧
        q.matrix b c = (↑(u*Frames.val D L.reverse.prod):Local.Mat n) by
    simpa only [List.reverse_reverse] using this l.reverse (by simpa only [List.mem_reverse])
  intro L
  induction L with
  | nil =>
    intro _
    obtain ⟨p,h,k⟩ := v
    exact ⟨p,.last h,by rw [List.reverse_nil,List.prod_nil,map_one,mul_one,k]⟩
  | cons x L ih =>
    intro h
    obtain ⟨p,a,y⟩ := h x List.mem_cons_self
    obtain ⟨q,d,j⟩ := ih fun w z => h w (List.mem_cons_of_mem _ z)
    rw [List.reverse_cons,List.length_append,List.length_singleton,List.prod_append,
      List.prod_singleton,map_mul,← mul_assoc,Units.val_mul,← y,← j]
    exact ⟨p.paste q,.first a d,(multiply b b c p.src q.src).symm⟩

end WilliamsSSE.Paper.Corner
end
