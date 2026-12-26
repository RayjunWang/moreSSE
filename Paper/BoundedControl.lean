import Paper.BoundedBank

/-!
# Finite control tables give primitive recursive step functions
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

theorem gate [Primcodable Q] (g : Gate Q k) : Primrec g.step := by
  cases g with
  | halt => exact Primrec.const none
  | go q => exact option_some.comp ((Primrec.const q).pair Primrec.id)
  | push i b q =>
    exact option_some.comp ((Primrec.const q).pair (change_slot i (top_prim b)))
  | pop i q =>
    exact option_some.comp ((Primrec.const q).pair
      (change_slot i (nat_div.comp Primrec.id (Primrec.const 2))))
  | branch i e q r =>
    have z := Primrec.eq.comp ((peek_prim e).comp (slot i)) (Primrec.const true)
    exact option_some.comp ((Primrec.ite z (Primrec.const q) (Primrec.const r)).pair Primrec.id)

theorem table [Fintype Q] [Primcodable Q] (D : Device Q k) : Primrec D.step := by
  let a := Fintype.equivFin Q
  have p : Primrec₂ (fun i => (D.gate (a.symm i)).step) :=
    fin_curry₁.mpr (fun i => gate _)
  refine (p.comp ((dom_finite a).comp fst) snd).of_eq ?_
  intro x
  simp [Device.step]

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
