import Paper.Periods

/-! # Comparing shift-equivalent partners of different sizes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours

variable {m n r k l N u : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {U : Mat m n} {V : Mat n m} {P : Mat m r} {Q : Mat r m}

theorem tail_move (s : Lag A B U V k) (h : Tail A N) : Tail B N := by
  intro d _ hd
  rw [← Streams.equal_count s d]
  exact h d hd

theorem cross {a b : SG.Vector N} (t : Tail A N)
    (hb : PrimitiveGraph B) (hc : PrimitiveGraph C)
    (s : Lag A B U V k) (q : Lag A C P Q l)
    (x : WordCost N A B U a) (y : WordCost N A C P b) (e : b-a ∈ group A N) :
    Realizes B C (V*P) := by
  obtain ⟨c,z⟩ := exists_cost N s.flip
  have f := WordCost.add s.left x z
  rw [s.first] at f
  have d := necessary (Actions.word (Action.Word.delay A k)) f
  apply (vector_criterion hb hc (compose s.flip q) (tail_move s t) _ (WordCost.add s.right z y)).mpr
  rw [← same_group s,add_comm,show b+c = b-a+(a+c) by abel]
  exact (group A N).add_mem e d

theorem trivial_target (b : PrimitiveGraph B) (s : Lag A B U V k)
    (i : m = 1) (x : A = 1) : B = 1 := by
  let : Nonempty (Fin n) := b.1
  rcases dichotomy b with ⟨_,e⟩|⟨p,hp,d⟩
  · exact e
  exact (no_growth s i x hp d).elim

theorem compare_fin (h : PrimitiveGraph A) (b : m ≤ u)
    (hb : Recurrent B) (hc : Recurrent C)
    (s : Lag A B U V k) (q : Lag A C P Q l) (e : cost u A B U = cost u A C P) :
    Realizes B C (V*P) := by
  have j := s.primitive hb h
  have f := q.primitive hc h
  rcases bounded h b with ⟨i,v⟩|d
  · exact trivial_pair (compose s.flip q) (trivial_target j s i v) (trivial_target f q i v)
  let : Nonempty (Fin m) := h.1
  have t : Tail A (degree u) := fun z _ lz => Growth.exists_period d (horizon_pos _) z lz.le
  apply cross t j f s q (priced _ s) (priced _ q)
  rw [e,sub_self]
  exact (group _ _).zero_mem

end WilliamsSSE.Paper.Partners
end
