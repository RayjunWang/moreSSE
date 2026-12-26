import Paper.BoundedControl

/-!
# Total iteration with absorbing halting states
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

def next (D : Device Q k) (p : Point Q k) := (D.step p).getD p

def run (D : Device Q k) (x : ℕ) := (next D)^[limit x] (D.start x)

def answer (D : Device Q k) (x : ℕ) : Bool := decide ((run D x).2 0 = 0)

theorem evaluate {D : Device Q k} {p q : Point Q k} (w : Track D m t p q) :
    (next D)^[t] p = q := by
  induction w with
  | nil => rfl
  | cons _ h _ ih =>
    rw [Function.iterate_succ_apply]
    simpa only [next,h,Option.getD_some] using ih

theorem exact_run {D : Device Q k} {q : Point Q k} {x : ℕ}
    (w : Track D m t (D.start x) q) (s : D.step q = none) (e : t ≤ limit x) :
    run D x = q := by
  obtain ⟨a,r⟩ := Nat.exists_eq_add_of_le e
  have fix : next D q = q := by rw [next,s]; rfl
  unfold run
  rw [r,Nat.add_comm,Function.iterate_add_apply,evaluate w]
  exact Function.iterate_fixed fix a

theorem primitive [Fintype Q] (D : Device Q k) : Primrec (answer D) := by
  let _ : Primcodable Q := Primcodable.ofEquiv _ (Fintype.equivFin Q)
  have start : Primrec D.start := (Primrec.const D.entry).pair (initial k)
  have step : Primrec (next D) := option_getD.comp (table D) Primrec.id
  have p : Primrec (run D) :=
    nat_iterate (h := fun _ => next D) limit_primitive start (step.comp snd).to₂
  exact (Primrec.eq.comp ((slot 0).comp (snd.comp p)) (Primrec.const 0)).decide

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
