import Paper.Fold
import Paper.CoinReduction

/-!
# Polynomial schedules for the identification parameters

We allow any polynomially bounded parameter sequence. In particular, both
the ordinary schedule and the schedule selected by the padded length fit.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID
open Rates Codec Protocol

theorem Rates.Poly.pow {w : ℕ → ℕ} (h : Poly w) (k : ℕ) :
    Poly fun n => (w n)^k := by
  induction k with
  | zero => simp only [pow_zero]; exact poly_const _
  | succ k ih => simp only [pow_succ]; exact ih.mul h

namespace Circuit

scoped instance dNe (p : Params) : NeZero p.d := ⟨p.d_pos.ne'⟩
scoped instance bNe (p : Params) : NeZero p.b := ⟨p.b_pos.ne'⟩
scoped instance wNe (p : Params) : NeZero p.w := ⟨p.w_pos.ne'⟩
scoped instance lamNe (p : Params) : NeZero p.lam := ⟨p.pos.ne'⟩
scoped instance hNe (p : Params) : NeZero p.h := by
  have := p.pos
  exact ⟨by unfold Params.h Params.steps; omega⟩

scoped instance gateInh (p : Params) : Nonempty (Gate p.d p.b p.h) :=
  ⟨.start 0 0⟩

def Scale (p : ℕ → Params) := Poly (fun n => (p n).lam)

theorem levels : Scale level :=
  poly_level 1 1 (by intro n; simp [level])

theorem padded : Scale Endpoint.parameter := by
  refine ⟨1,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (level 0).threshold] with n hn
  rw [pow_one]
  exact (Endpoint.param_le _).trans (Endpoint.fits hn)

namespace Scale
variable {p : ℕ → Params} (hp : Scale p)
include hp

theorem lam : Poly (fun n => (p n).lam) := hp
theorem d : Poly (fun n => (p n).d) := ((poly_const 2).mul hp.lam).add (poly_const 2)
theorem steps : Poly (fun n => (p n).steps) := (poly_const 2).mul hp.lam
theorem h : Poly (fun n => (p n).h) :=
  hp.steps.of_bound fun _ => Nat.sub_le _ _
theorem b : Poly (fun n => (p n).b) := ((poly_const 7).mul hp.lam).add (poly_const 3)
theorem g : Poly (fun n => (p n).g) :=
  ((poly_const 6).mul hp.lam).of_bound fun n => (p n).field_bounds.2
theorem threshold : Poly (fun n => (p n).threshold) :=
  ((poly_const 357).mul (hp.lam.pow 3)).of_bound fun n => (p n).threshold_bounds.2
theorem m : Poly (fun n => (p n).m) :=
  hp.threshold.of_bound fun _ => by unfold Params.threshold; omega
theorem w : Poly (fun n => (p n).w) :=
  ((poly_const 22).mul hp.lam).of_bound fun n => (p n).width_bounds.2
theorem word : Poly (fun n => (p n).n) :=
  ((poly_const 640).mul (hp.lam.pow 4)).of_bound fun n => (p n).word_bounds.2
theorem q : Poly (fun n => (p n).q) :=
  ((poly_const 688).mul (hp.lam.pow 4)).of_bound fun n => (p n).output_bound
theorem view : Poly (fun n => (p n).viewBits) :=
  hp.w.mul (hp.word.add hp.q)
theorem tau : Poly (fun n => (p n).tau) := hp.lam.add (poly_const 1)
theorem k : Poly (fun n => (p n).k) := hp.view.add ((poly_const 3).mul hp.tau)
theorem rounds : Poly (fun n => (p n).rounds) := (poly_const 3).mul hp.tau
theorem verifier : Poly (fun n => (p n).k + (p n).viewBits - 1) :=
  (hp.k.add hp.view).of_bound fun _ => Nat.sub_le _ _
theorem coins : Poly (fun n => (p n).proverCoins) :=
  (hp.w.mul (((poly_const 2).mul hp.word).add ((poly_const 3).mul hp.q))).add
    ((poly_const 3).mul hp.tau)
theorem endpoints : Poly (fun n => (p n).endpointBits) :=
  hp.threshold.of_bound fun _ => by unfold Params.threshold; omega
theorem index :
    Poly (fun n => Fintype.card (Idx (p n).d (p n).b (p n).h)) :=
  hp.word.of_bound fun n => by rw [Fintype.card_congr (Codec.index _),Fintype.card_fin]
theorem gate :
    Poly (fun n => Fintype.card (Gate (p n).d (p n).b (p n).h)) :=
  hp.q.of_bound fun n => by rw [Fintype.card_congr (Codec.gates _),Fintype.card_fin]

end Scale
end Circuit
end SSEID
end
