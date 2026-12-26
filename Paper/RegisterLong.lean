import Paper.RegisterTotal

/-! # Extending individual digit procedures to arbitrary certificates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

open Finset

theorem Read.extend (h : Read Γ f) (e : ∀ x, Γ.env x=[]) (t : Can Δ Δ.size)
    {tag : Y → ℕ} (k : Can Δ tag) :
    ∃ g, Read Δ g ∧ ∀ y x, tag y=Γ.tag x → Δ.size y=Γ.size x → g y=f x := by
  obtain ⟨a,p,r⟩ := h.width
  obtain ⟨d,q,w⟩ := p.extend e t k
  obtain ⟨j,c,b⟩ := (h.access (origin p) (index p)).extend (fun z => e z.1)
    (t.pull (origin q)) ((k.pull (origin q)).pair (index q))
  let v (y : Y) (i : ℕ) := if l : i < d y then j ⟨y,i,l⟩ else 0
  have s : Stream Δ d (fun y i => 2^i*v y i) := by
    intro Z Θ u i m l
    exact ((c.pull (u.item q m l)).read.shl m).congr fun z => by
      dsimp only [v]
      rw [dif_pos (l z)]
      rfl
  refine ⟨_,s.sum q,?_⟩
  intro y x Yt Ys
  have z := w y x Yt Ys
  refine Eq.trans ?_ ((digit_build (f x) (d y)).trans (Nat.mod_eq_of_lt (by rw [z];exact r x)))
  apply Finset.sum_congr rfl
  intro i l
  have hi := mem_range.mp l
  dsimp [v]
  rw [dif_pos hi]
  exact congrArg (2^i * ·) (b ⟨y,i,hi⟩ ⟨x,i,z ▸ hi⟩
    (congrArg (fun k => Nat.pair k i) Yt) Ys)

theorem Signed.extend {r : X → ℤ} (h : Signed Γ r) (e : ∀ x, Γ.env x=[]) (t : Can Δ Δ.size)
    {tag : Y → ℕ} (k : Can Δ tag) :
    ∃ s, Signed Δ s ∧ ∀ y x, tag y=Γ.tag x → Δ.size y=Γ.size x → s y=r x := by
  obtain ⟨f,p,q⟩ := h.pos.extend e t k
  obtain ⟨g,u,v⟩ := h.neg.extend e t k
  exact ⟨_,(Signed.natural p).sub (.natural u),fun y x l m => by
    rw [q y x l m,v y x l m];exact split_int _⟩

end WilliamsSSE.Paper.Machine
end
