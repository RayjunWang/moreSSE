import Paper.UpperFlags

/-! # Compatible normalizers for an invariant summand and its quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}
variable {r : (I ⊕ J) ≃ K} {W : Matrix K K R}
  {P : Matrix I I Z} {Q : Matrix J J Z} {F : Matrix K K Z} {N : ℕ}
variable {M T G : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  [AddCommGroup G] [Module Z G] {a b : I → M} {c d₀ : J → T} {x y₀ : K → G}

theorem exists_lift (hk : 0 < k) (t : Lifts e k P P a b) (w : Lifts d k Q Q c d₀)
    (q : Bridge.Pair F F x y₀) (h : Q.det.coeff 0=1)
    (p : Flags r F P Q) (l : Flags r q.L t.L w.L) (j : Flags r q.D t.D w.D) :
    ∃ s : Lifts (numbered r e d) k F F x y₀,
      s.relative hk = t.relative hk * w.relative hk := by
  obtain ⟨D,g⟩ := inv_at Q k h
  obtain ⟨W,bW,oW⟩ := (p.map (reduce k)).normalize t.src w.src g
  obtain ⟨U,bU,oU⟩ := l.lifts t.left_lift w.left_lift w.det
  obtain ⟨V,bV,oV⟩ := j.lifts t.right_lift w.right_lift w.det'
  let s := Spectral.supplied q bW bU bV
  have f : s.raw=t.raw*w.raw := factor_word (reduce k) oW oU oV s.kernel t.kernel w.kernel
  refine ⟨s,?_⟩
  rw [Lifts.relative,f,strip_mul _ _ _ t.kernel]
  rfl

def labels (I : Type) [Fintype I] : I ↪ ℕ :=
  (Fintype.equivFin I).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

theorem pair_lifts (hk : 0 < k) (u : Bridge.Pair P P a b) (v : Bridge.Pair Q Q c d₀)
    (q : Bridge.Pair F F x y₀) (h : P.det.coeff 0=1) (g : Q.det.coeff 0=1)
    (p : Flags r F P Q) (l : Flags r q.L u.L v.L) (j : Flags r q.D u.D v.D) :
    ∃ (s : Lifts (numbered r (labels I) (labels J)) k F F x y₀)
      (t : Lifts (labels I) k P P a b) (w : Lifts (labels J) k Q Q c d₀),
      s.relative hk = t.relative hk * w.relative hk := by
  obtain ⟨U,hU⟩ := u.left (labels I)
  obtain ⟨V,hV⟩ := u.right (labels I)
  obtain ⟨W,hW⟩ := Elementary.normalizer (labels I) k h
  obtain ⟨U',hU'⟩ := v.left (labels J)
  obtain ⟨V',hV'⟩ := v.right (labels J)
  obtain ⟨W',hW'⟩ := Elementary.normalizer (labels J) k g
  let t := Spectral.supplied u hW hU hV
  let w := Spectral.supplied v hW' hU' hV'
  obtain ⟨s,d⟩ := exists_lift hk t w q g p l j
  exact ⟨s,t,w,d⟩

end WilliamsSSE.Paper.Upper
end
