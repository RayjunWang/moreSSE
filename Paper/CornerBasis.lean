import Paper.CornerSpan

/-! # Simultaneous bounds on each basis, the action table and the marked element -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {a : Gauge (part e)} {r H N : ℕ}

structure BasisSize (Λ : Subring E) (o : Basis (Fin s) ℚ E)
    (e : E) (b : Basis (Fin n) ℚ (part e)) (N : ℕ) : Prop extends Data Λ o e b where
  entries : ∀ i, limited o N (b i).val
  action : Forms.Vertex (Forms.cap n N) (model o b)
  marked : ∀ i, |b.repr (base fixed) i| ≤ (Forms.cap n N:ℚ)

theorem basis (a₀ : finrank ℚ (part e) = n)
    (p : e*e=e) (u : e ∈ Λ) (v : Forms.Integral Λ.toAddSubgroup o)
    (h : Forms.ProductBound o r) (l : limited o H e) :
    ∃ b : Basis (Fin n) ℚ (part e), BasisSize Λ o e b (room s n r H) := by
  let _ : FiniteDimensional ℚ E := Module.Finite.of_basis o
  obtain ⟨a,q⟩ := peak_exists o e
  obtain ⟨b,m,sb⟩ := bound a₀ p u v h l q
  have w : Model (grid Λ e) (ops o 1 e) := acts (chosen_span p u v h l q) v
  have z := regular h q v
  let N := room s n r H
  refine ⟨b,⟨v,p,u,m⟩,fun i j => (q.bound (b i) j).trans (sb.small i),?_,?_⟩
  · have t : Forms.work s r ≤ N := by unfold N room;omega
    exact Forms.tuple_bound w z (by exact_mod_cast t) m sb
  intro i
  have y := coordinate (scale_grid n N) sb z (base p) i
  rw [Fintype.card_fin] at y
  have hi : H ≤ N := by unfold N room;omega
  have ni : (1:ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by unfold N room; omega)
  have a' : a (base p) ≤ (N:ℚ)*N := (small_base p l q).trans ((show (H:ℚ) ≤ N by
    exact_mod_cast hi).trans (le_mul_of_one_le_left (by positivity) ni))
  have t := y.trans (mul_le_mul_of_nonneg_left a' (by positivity))
  change _ ≤ (Forms.cap n N:ℚ)
  unfold Forms.cap
  exact_mod_cast t

end WilliamsSSE.Paper.Corner
end
