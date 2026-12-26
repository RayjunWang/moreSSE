import Paper.WalkSegment
import Paper.Preserved

/-! # Recognizing a periodic point by its unique visit to a mark -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Subdivision WilliamsSSE.Periods
open Matrix
variable {I J K : Type} {a b d m n i : ℕ}
  {A : Matrix I I ℕ} {F : ℕ → Matrix I I ℕ} {x y z : I}
open scoped Fin.CommRing Fin.NatCast

variable [NeZero d] {e : Fin m ≃ I}

theorem Segment.point (v : Segment A x x d) (e : Fin m ≃ I) :
    ∃ p : Point d (number A e), ∀ i, site e p i = v.v i.val := by
  let f : Signal d m := fun i => (e.symm (v.v i.val),0)
  have t : Fits (number A e) f := by
    intro i
    simp only [f,number,Matrix.submatrix_apply,Equiv.apply_symm_apply]
    have h : v.v (i+1).val = v.v (i.val+1) := by
      rw [show i+1 = ((i.val+1:ℕ) : Fin d) by simp,Fin.val_natCast]
      rcases (show i.val+1 ≤ d from i.isLt).eq_or_lt with q|q
      · rw [q,Nat.mod_self,v.first,v.last]
      · rw [Nat.mod_eq_of_lt q]
    rw [h]
    exact v.step _ i.isLt
  exact ⟨⟨f,t⟩,fun i => e.apply_symm_apply _⟩

theorem full_at {v : I → J} {j : J} (x : Point d (number A e))
    (h : ∀ i, v (site e x i) = j ↔ i = 0) : Full x.val := by
  intro i t
  have a := t 0
  rw [zero_add] at a
  exact (h i).mp (by rw [show site e x i = site e x 0 from congrArg (fun u => e u.1) a]
                     exact (h 0).mpr rfl)

theorem full_first (x : Point d (number A e)) {j : I}
    (h : ∀ i, site e x i = j ↔ i = 0) : Full x.val := full_at (v:=id) x h

theorem loop_visit (s : Expansion F) (α : Fin m ≃ I ⊕ s.R)
    (h : F (d-1) x x ≠ 0) :
    ∃ p : Exact d (number s.graph α), site α p.val 0 = .inl x ∧
      ∀ i, i ≠ 0 → ∃ j, site α p.val i = .inr j := by
  obtain ⟨u,t⟩ := private_edge s (NeZero.pos d) h
  obtain ⟨v,w⟩ := u.point α
  have f : site α v 0 = .inl x := (w 0).trans u.first
  have r (i : Fin d) (g : i ≠ 0) : ∃ j, site α v i = .inr j := by
    rw [w]
    exact t _ (Nat.pos_of_ne_zero (by intro u;exact g (Fin.ext u))) i.isLt
  have y : Full v.val := by
    apply full_first (j := .inl x) (e:=α) (A:=s.graph)
    intro i
    constructor
    · intro a
      by_contra b
      obtain ⟨j,l⟩ := r i b
      rw [l] at a
      contradiction
    · rintro rfl
      exact f
  exact ⟨⟨v,y⟩,f,r⟩

theorem around_two {a b : ℕ} (s : Expansion F) (α : Fin m ≃ I ⊕ s.R)
    (ha : 0 < a) (hb : 0 < b) (eq : a+b = d) {i j : I} (ne : i ≠ j)
    (u : F (a-1) i j ≠ 0) (v : F (b-1) j i ≠ 0) :
    ∃ p : Exact d (number s.graph α), site α p.val 0 = .inl i ∧
      site α p.val (a : Fin d) = .inl j := by
  subst d
  obtain ⟨r,fr⟩ := private_edge s ha u
  obtain ⟨t,ft⟩ := private_edge s hb v
  obtain ⟨p,h⟩ := (r.join t).point α
  have h₀ : site α p 0 = .inl i := (h 0).trans (r.join t).first
  have h₁ : site α p (a : Fin (a+b)) = .inl j := by
    rw [h,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    simp only [Segment.join,lt_self_iff_false,if_false,Nat.sub_self,t.first]
  have h₂ : Full p.val := by
    apply full_first (j := .inl i) (e:=α) (A:=s.graph)
    intro l
    constructor
    · intro q
      by_contra z
      have u₀ : 0 < l.val := Nat.pos_of_ne_zero (by intro u;exact z (Fin.ext u))
      rw [h] at q
      simp only [Segment.join] at q
      split at q
      · rename_i c
        obtain ⟨j,g⟩ := fr _ u₀ c
        rw [g] at q
        contradiction
      · rename_i c
        by_cases y : l.val = a
        · rw [y,Nat.sub_self,t.first] at q
          exact ne (Sum.inl.inj q).symm
        obtain ⟨j,g⟩ := ft (l.val-a) (by omega) (by have := l.isLt; omega)
        rw [g] at q
        contradiction
    · rintro rfl
      exact h₀
  exact ⟨⟨p,h₂⟩,h₀,h₁⟩

end WilliamsSSE.Paper.Decoration
end
