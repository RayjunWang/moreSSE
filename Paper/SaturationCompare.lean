import Paper.SaturationWord

/-! # A prescribed lift gives the comparison for every common normalizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence
variable {e : I ↪ ℕ} {v y : St (RingAt k)} {P Q T D : Matrix I I Z}
  {a b : I → M}

theorem pay (hk : 0 < k) (h : Relative (aug hk) v) (u : Lift e v T)
    (r : Lift (k:=k) e 1 D) (p : Elementary.layer P 0 = 1)
    (z : T*P = Q*D) (d : Marks.cols b T = a) :
    ∃ t : Lifts e k P Q a b, t.relative hk = v := by
  let pair : Bridge.Pair P Q a b := ⟨T,D,z,u.det,r.det,d,u.stable,r.stable⟩
  have m := congrArg (reduce k).mapMatrix z
  rw [map_mul,map_mul,u.low h.1,r.low (map_one _),Matrix.one_mul,Matrix.mul_one] at m
  obtain ⟨W,w⟩ := Elementary.normalizer e k (Detection.det_initial p)
  obtain ⟨l,y,q⟩ := u.word
  obtain ⟨i,j,t⟩ := r.word
  let ticket : Lifts e k P Q a b := ⟨pair,l,i,y,j,W,w,by rw [← m];exact w⟩
  refine ⟨ticket,?_⟩
  have c := kernel_central h.1 W
  change strip (aug hk) (W⁻¹ * push (reduce k) l * W * (push (reduce k) i)⁻¹) = v
  rw [q,t,inv_one,mul_one,mul_assoc,c.eq,inv_mul_cancel_left,strip,h.2,map_one,inv_one,mul_one]

theorem model_after (h : Model P a) (u : T.det = 1) (r : D.det = 1)
    (z : T*P = Q*D) : Model Q (Marks.cols a T.adjugate) ∧
      Marks.cols (Marks.cols a T.adjugate) T = a := by
  have e : T.adjugate * T = 1 := by rw [adjugate_mul,u,one_smul]
  have f : T * T.adjugate = 1 := by rw [mul_adjugate,u,one_smul]
  have l : D * D.adjugate = 1 := by rw [mul_adjugate,r,one_smul]
  have y : D.adjugate * D = 1 := by rw [adjugate_mul,r,one_smul]
  have g := (h.row e f).column y
  rw [z,Matrix.mul_assoc,l,Matrix.mul_one] at g
  exact ⟨g,by rw [← cols_mul,e,cols_id]⟩

end WilliamsSSE.Paper.Saturation
end
