import Paper.Periods
import Paper.Spectrum
import Paper.Outer

/-!
# Corollary 14.4 on full shifts

First delete transient vertices by elementary strong equivalences.
On the recurrent presentation, multiplication of a return loop gives
a positive diagonal at the stable power. Vanishing minors then force
all entries of this power to be positive.
-/

set_option autoImplicit false
namespace WilliamsSSE.Paper
open Williams Williams.Components Signed Spectrum Outer
open Polynomial Matrix

variable {m q : ℕ} {A : Mat m m}

theorem sse_detP {X Y : Square} (w : SSE X Y) : detP X.2 = detP Y.2 := by
  induction w with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨U,V,h,h'⟩ := e
    rw [ih,h,h']
    exact Spectrum.elementary U V

theorem scalar_detP (q : ℕ) : LinearDet (scalar q) q := by
  unfold LinearDet detP charpolyRev
  simp [mul_comm]

theorem stable_diagonal (h : LinearDet A q) (hq : 0 < q) (r : Recurrent A) (i : Fin m) :
    0 < (A^Fintype.card (Fin m)) i i := by
  let c := Fintype.card (Fin m)
  have hi : 0 < c := by have := i.isLt; simp [c]; omega
  obtain ⟨u,hu,hv⟩ := r i
  have h1 : 0 < (A^(u*c)) i i :=
    (Nat.pos_of_ne_zero hv).trans_le (multiply_loop hv (Nat.mul_pos hu hi) (dvd_mul_right _ _))
  have h2 : c ≤ u*c := by simpa using Nat.mul_le_mul_right c hu
  have hh := later (recurrence h hq) (u*c-c)
  change A^(u*c-c+c) = (q^(u*c-c)) • (A^c) at hh
  rw [Nat.sub_add_cancel h2] at hh
  rw [hh,Matrix.smul_apply,smul_eq_mul] at h1
  exact Nat.pos_of_mul_pos_left h1

theorem recurrent_positive (h : LinearDet A q) (hq : 0 < q) (r : Recurrent A) :
    PrimitiveGraph A := by
  let : Nonempty (Fin m) := Spectrum.nonempty h hq
  refine ⟨inferInstance,Fintype.card (Fin m),Fintype.card_pos,fun i j hij => ?_⟩
  have he := minors h hq i i j j
  dsimp only at he
  rw [hij,zero_mul] at he
  exact (Nat.mul_pos (stable_diagonal h hq r i) (stable_diagonal h hq r j)).ne' he

theorem recurrent_lag (h : LinearDet A q) (hq : 0 < q) (r : Recurrent A) :
    ∃ (U : Mat m 1) (V : Mat 1 m), Lag A (scalar q) U V (Fintype.card (Fin m)) := by
  obtain ⟨k⟩ := Spectrum.nonempty h hq
  obtain ⟨U,V,e,hu,hv⟩ := factors _ k (stable_diagonal h hq r k) (minors h hq)
  obtain ⟨h₁,h₂,h₃⟩ := Outer.pair (recurrence h hq) U V e hu hv
  exact ⟨U,V,⟨h₁,h₂,e,h₃⟩⟩

theorem recurrent_full (h : LinearDet A q) (hq : 2 ≤ q) (r : Recurrent A) :
    SSE ⟨m,A⟩ ⟨1,scalar q⟩ := by
  have hq' : 0 < q := by omega
  have ht : SG.Tail (scalar q) 1 := fun d _ hd =>
    double_loop (A:=scalar q) 0 hq d (by omega)
  have hs : PrimitiveGraph (scalar q) := by
    refine ⟨inferInstance,1,by decide,fun i j => ?_⟩
    rw [pow_one,scalar_apply]
    omega
  obtain ⟨U,V,hl⟩ := recurrent_lag h hq' r
  have hr := all_periods hs (recurrent_positive h hq' r) (SG.reverse_lag hl) ht
  have he := (finite_chain _ _).mp (realizes_sse hr)
  exact (finite_chain _ _).mpr he.rev

/-- No irreducibility or nonemptiness hypothesis on the original input. -/
theorem full_shift (A : Mat m m) (hq : 2 ≤ q) :
    SSE ⟨m,A⟩ ⟨1,scalar q⟩ ↔ detP A = 1 - C (q:ℚ) * X := by
  constructor
  · intro w
    exact (sse_detP w).trans (scalar_detP q)
  · intro h
    obtain ⟨Y⟩ := recurrent_model A
    let e := (Fintype.equivFin Y.State).symm
    let B := Y.graph.submatrix e e
    have hw : SSE ⟨m,A⟩ ⟨Fintype.card Y.State,B⟩ := finite_word Y.path (Equiv.refl _) e
    have hb : LinearDet B q := (sse_detP hw).symm.trans h
    exact hw.trans (recurrent_full hb hq (Corners.rec_change Y.live e))

end WilliamsSSE.Paper
