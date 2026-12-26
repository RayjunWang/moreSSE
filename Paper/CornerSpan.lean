import Paper.CornerGauge

/-! # The projected order basis spans the summand in a small ball -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {a : Gauge (part e)} {r H N : ℕ}

def limited (o : Basis (Fin s) ℚ E) (H : ℕ) (e : E) := ∀ i, |o.repr e i| ≤ (H:ℚ)

theorem small_base (p : e*e=e) (l : limited o H e) (q : Peak a (observe o e)) :
    a (base p) ≤ H := q.le (by positivity) l

theorem generate (p : e*e=e) (o : Basis (Fin s) ℚ E) (x : part e) :
    ∑ i, o.repr x.val i • (rep e (o i) (base p)) = x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [SetLike.val_smul,rep_apply,← smul_mul_assoc,← Finset.sum_mul,o.sum_repr]
  exact x.property

theorem chosen_span (p : e*e=e) (u : e ∈ Λ) (v : Forms.Integral Λ.toAddSubgroup o)
    (h : Forms.ProductBound o r) (l : limited o H e) (q : Peak a (observe o e)) :
    short (grid Λ e) a ((Forms.work s r * H:ℕ):ℚ) = ⊤ := by
  apply top_unique
  intro x _
  rw [← generate p o x]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  refine member (Λ.mul_mem (show o i ∈ Λ from v.1 i) u) ?_
  rw [Nat.cast_mul]
  exact (action h q i _).trans (mul_le_mul_of_nonneg_left (small_base p l q) (by positivity))

theorem acts {R : ℚ} (h : short (grid Λ e) a R = ⊤)
    (v : Forms.Integral Λ.toAddSubgroup o) : Model (grid Λ e) (ops o 1 e) := by
  constructor
  · apply top_unique
    rw [← h]
    exact Submodule.span_mono (fun _ e => e.1)
  rintro (_|i) x hx
  · exact Λ.mul_mem Λ.one_mem (show x.val ∈ Λ from hx)
  · exact Λ.mul_mem (show o i ∈ Λ from v.1 i) (show x.val ∈ Λ from hx)

def room (s n r H : ℕ) := 2+H+Forms.work s r+n*(Forms.work s r*H)

theorem bound [FiniteDimensional ℚ E] (a₀ : finrank ℚ (part e) = n)
    (p : e*e=e) (u : e ∈ Λ) (v : Forms.Integral Λ.toAddSubgroup o)
    (h : Forms.ProductBound o r) (l : limited o H e) (q : Peak a (observe o e)) :
    ∃ b : Basis (Fin n) ℚ (part e), Forms.chosen (grid Λ e) (room s n r H) a b := by
  have t := chosen_span p u v h l q
  exact Forms.choose a₀ (acts t v) (H:=Forms.work s r*H)
    ⟨regular h q v,t⟩ (by unfold room;omega)

end WilliamsSSE.Paper.Corner
end
