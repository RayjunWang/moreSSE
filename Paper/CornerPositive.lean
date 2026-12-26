import Paper.CornerSequence

/-! # A signed path gives an exact product of small positive rational arrows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s m k ℓ N r : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {u v : (Local.Mat n)ˣ}
variable {S : Type} [AddCommGroup S] {τ σ : E → S}

def frameBits (s n ℓ k r : ℕ) :=
  let d := Frames.endBits (s+1) n ℓ k
  let h := Frames.cycleBits (s+1) n ℓ k
  d + price n r r d + h + price n r r h

theorem positive_pieces [Finite S]
    (a : BasisSize Λ o e b N) (d : BasisSize Λ o f c N) (w : Forms.Fits N r)
    (p : Frames.Through ℓ m (vertex o c) (vertex o b) u)
    (h : Colors e f σ τ) (g : Forms.Fits (Nat.card S) k)
    (t : τ (readFrame a.fixed b c (u:Local.Mat n))=0) :
    let B := frameBits s n ℓ k r
    ∃ q : Fraction e f, Pieces (Small Λ o B σ) (Small Λ o B τ) m q ∧
      q.forward=readFrame a.fixed b c (u:Local.Mat n) := by
  intro B
  obtain ⟨v,l,j,y,z,len,bnd,eq⟩ := p.positive (h.signs a.toData) g
    (h.change a.toData d.toData) t
  have fin := piece a d w j y z (ℓ:=B) (by unfold B frameBits;dsimp;omega)
    (by unfold B frameBits;dsimp;omega)
  have mid (x : Frames.Aut (vertex o b)) (i : x ∈ l) :
      ∃ p : Fraction e e, Small Λ o B σ p ∧
        p.matrix b b = (↑(Frames.val (vertex o b) x) : Local.Mat n) := by
    obtain ⟨s₁,s₂⟩ := bnd x i
    exact piece a a w x.property s₂ s₁ (by unfold B frameBits;dsimp;omega)
      (by unfold B frameBits;dsimp;omega)
  obtain ⟨q,q₀,q₁⟩ := read_list _ l mid fin
  rw [eq] at q₁
  rw [len] at q₀
  exact ⟨q,q₀,(read_pair a.fixed q q₁).symm⟩

end WilliamsSSE.Paper.Corner
end
