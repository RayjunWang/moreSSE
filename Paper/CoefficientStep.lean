import Paper.CoefficientSquare
import Paper.CoefficientConstants

/-! # The initial and later steps have the same cyclic generator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}

def stamp (h : 0 < N) (q : ℕ) : Cut N q 1 →+* ℤ :=
  Ideal.Quotient.lift (Ideal.span {relator N q 1}) (aug h) (by
    intro x e
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp e
    simp [relator,aug_zero])

theorem stamp_eq (h : 0 < N) (q : ℕ) (x : RingAt N) :
    stamp h q (out N q 1 x) = aug h x := rfl

theorem first_split (h : 0 < N) (q : ℕ) :
    Split (stamp h q) (eta N q 0) (varT N q 0) where
  kill := cut_kill N q 0
  small := aug_zero h
  ker := by
    intro x e
    obtain ⟨a,rfl⟩ := out_onto _ _ _ x
    exact map_dvd (out N q 1) ((Residues.aug_ideal h _).mp e)

theorem first_step (h : 0 < N) {z : St (RingAt N)} (w : push (aug h) z=1)
    (e : push (out N q 0) z=1) :
    ∃ k : ℤ, top (eta N q 0) (varT N q 0) ^ k = push (out N q 1) z := by
  apply (first_split h q).excision _ (down_onto N q 0) (down_ker N q 0)
  · rw [pushed]
    exact e
  · rw [pushed]
    exact w
  simp [eta,relator]

theorem one_step {z : St (RingAt N)} (w : Relative (aug h) z) (v : i < N)
    (a : 0 < q) (e : push (out N q i) z=1) :
    ∃ k : ℤ, top (eta N q i) (varT N q i) ^ k = push (out N q (i+1)) z := by
  by_cases g : i=0
  · subst i;exact first_step h w.2 e
  apply cyclic (square (Nat.pos_of_ne_zero g) v a) (down N q i) (down_onto _ _ _)
  · intro x hx
    obtain ⟨b,rfl⟩ := down_ker N q i x hx
    exact ⟨b,mul_comm ..⟩
  · rw [pushed];exact e
  exact push_kernel _ (out_onto _ _ _) w.1

end WilliamsSSE.Paper.Coefficients
end
