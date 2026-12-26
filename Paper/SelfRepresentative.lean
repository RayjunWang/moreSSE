import Paper.SelfClear

/-! # Every permutation is realized in one pair of finite boxes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}
open WilliamsSSE.Linear (endos Frame Pair tick dual forward)
variable {P : Type} [PartialOrder P] {r s : Fin m → P}
open WilliamsSSE.Linear (Dense Near seed radius radius_mono)

open LagSearch (Box value limit)
variable [Fintype E]

def threshold (m K : ℕ) (v : Linear.Parameters) :=
  Linear.total m v.1 v.2.1 (size m v.2.2 K)

theorem bounded (c : Classifier A E) (ra : Recurrent A) (z : Linear.Ready A A q b d)
    (w : Lag A A U V k) :
    ∃ l X Y, l ≤ Linear.total m q b (size m d (Fintype.card E)) ∧
      ∃ h : Lag A A X Y l, c.permutation h = c.permutation w := by
  let a := Linear.standard z.left
  obtain ⟨s,T,g,p,_⟩ := ShortLag.matching z.positive z.left z.right w
  obtain ⟨hd,hn⟩ := z.questions z.left
  obtain ⟨X,h,e⟩ := changed_base c a z.positive hd (hn s g) p
  have h' := h
  obtain ⟨_,_,f,_⟩ := h'
  obtain ⟨l,R,S,j,v,t⟩ := clear z.positive a g z.first h (eventual ra w e f.lag.forward)
  exact ⟨l,R,S,j,v,(views_iff c v w).mp (t.trans e)⟩

theorem boxed (c : Classifier A E) (ra : Recurrent A) (v : Linear.Parameters)
    (z : Linear.Ready A A v.1 v.2.1 v.2.2) (w : Lag A A U V k) :
    let t := threshold m (Fintype.card E) v
    ∃ (x y : Box (limit A A t)) (h : Lag A A (value x) (value y) (t+(t+t))),
      c.permutation h=c.permutation w := by
  let t := threshold m (Fintype.card E) v
  obtain ⟨l,X,Y,g,h,p⟩ := bounded c ra z w
  obtain ⟨x,y,e,s⟩ := LagSearch.normal_pair (d:=t) h g
  exact ⟨x,y,s,(time_same c h s e).trans p⟩

end WilliamsSSE.Paper.SelfAction
end
