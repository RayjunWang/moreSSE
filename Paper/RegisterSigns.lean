import Paper.RegisterColorSum

/-! # The two color vectors for a period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}

variable [∀ x, NeZero (d x)]

theorem rotation_val (N d : ℕ) [NeZero d] (i : Fin d) (j : Fin N) :
    (SG.rotation N d i j).val = if d=j.val+1 then i.val else 0 := by
  simp only [SG.rotation,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split
  next h => subst d;rfl
  next _ => rfl

theorem Colors.rotation {i : ∀ x, Fin (d x)} (p : Can Γ d) (s : Index Γ i) :
    Colors Γ (fun x => SG.rotation (N x) (d x) (i x)) := by
  intro Y Δ v j t
  refine (((p.pull v).eq (t.can.add (.lit 1))).ite (s.can.pull v) (.lit 0)).congr fun y => ?_
  exact (rotation_val ..).symm

def twiceAt (d j : ℕ) := d*2^j + d*2^j
instance twiceAt_ne (d j : ℕ) [NeZero d] : NeZero (twiceAt d j) := by
  unfold twiceAt;infer_instance

theorem sign_sum (N d : ℕ) [NeZero d] :
    SG.sign N d = ∑ j ∈ range N, SG.rotation N (twiceAt d j) (Orbits.half (twiceAt d j)) := by
  have e (l : ℕ) : SG.sign N d =
      (∑ j ∈ range l, SG.rotation N (twiceAt d j) (Orbits.half (twiceAt d j))) +
        SG.sign N (d*2^l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,add_assoc,pow_succ,← mul_assoc,mul_two]
      exact ih.trans (congrArg (_ + ·) (SG.link N (d*2^l)))
  have z : N < d*2^N :=
    Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  simpa only [SG.beyond N _ z,add_zero] using e N

theorem Colors.sign (p : Can Γ N) (r : Short Γ N) (q : Can Γ d) :
    Colors Γ (fun x => SG.sign (N x) (d x)) := by
  refine (Colors.sumRange (F:=fun x i =>
    SG.rotation (N x) (twiceAt (d x) i) (Orbits.half _)) p ?_).congr
    fun _ => (sign_sum ..).symm
  intro Y Δ v i k t
  have b := (q.pull v).mul ((Can.lit 2).power k ((r.pull v).mono fun y => (t y).le))
  have w : Can Δ (fun y => twiceAt (d (v y)) (i y)) := b.add b
  exact Colors.rotation (i:=fun _ => Orbits.half _) w (w.div (.lit 2))

end WilliamsSSE.Paper.Machine
end
