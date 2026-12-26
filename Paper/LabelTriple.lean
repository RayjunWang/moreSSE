import Paper.LabelShears

/-! # The displayed ten factors and the extension fixing the ones vector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}
open Williams.Layer Symbols
open scoped Fin.CommRing
variable {N : ℕ} {v : ∀ x, SG.Vector (n x)}

theorem pair (h : Brief Γ d) (b : Brief Γ n) (t : Colors Γ v) :
    Two Γ d (fun y => Factorial.pair (v y)) := by
  have s := Two.lower (label_q h b t).neg
  have l := ((s.mul (Two.upper (label_x h b t).neg) h).mul (Two.lower Through.time) h).mul
    (Two.upper (label_p h b t)) h
  have e : Two Γ d (fun _ => east 1) := Two.upper Through.one
  have u := (e.mul (Two.lower Through.one.neg) h).mul e h
  have r := Two.lower (label_r h b t)
  have f := (r.mul (Two.upper (label_f h b t).neg) h).mul r h
  exact l.mul (u.mul f h) h

theorem triple (h : Brief Γ d) (b : Brief Γ n) (t : Colors Γ v) (i j : Slot) :
    Through Γ d (fun y => Factorial.triple (v y) i j) := by
  have r := pair h b t
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩
  · exact r i j
  · exact Through.one.sub ((r i 0).add (r i 1))
  · exact Through.zero
  · exact Through.one.congr fun _ => by simp [Factorial.triple,left]

end WilliamsSSE.Paper.Fast.Materialize
end
