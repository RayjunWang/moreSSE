import Paper.TapeCompiled

/-! # One polynomial bound for stack lengths and log running time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {Q : Type} {k m i j x y l d : ℕ}

theorem Track.mono {M : Device Q k} {a b : Point Q k} (h : Track M m d a b)
    (e : m≤l) : Track M l d a b := by
  induction h with
  | nil z => exact .nil (fun i => (z i).trans e)
  | cons z t _ ih => exact .cons (fun i => (z i).trans e) t ih

theorem compiled_halt (p : Cmd) (s : List ℕ) : (compile p).step (pos p [] s)=none := by
  change (dispatch p (pc p []).val).step _=_
  rw [pc_val (Finset.mem_insert_self ..)]
  rfl

theorem Exec.full {p : Cmd} {t : List ℕ} (v : Exec m p [x] t) (z : x≤m) :
    Reaches (compile p) m ((compile p).start x) (pos p [] t) := by
  refine v.simulate (P:=p) (l:=[]) ⟨Finset.subset_insert ..,le_rfl⟩ ?_
  intro i
  change get [x] i.val ≤ m
  cases i.val with
  | zero => exact z
  | succ i => simp [get]

def Computes (M : Device Q k) (P : Polynomial ℕ) (n f g : X → ℕ) :=
  ∀ x, ∃ t : ℕ, ∃ a : Point Q k,
    Track M (2^P.eval (n x)-1) t (M.start (f x)) a ∧
    M.step a=none ∧ a.2 0=g x ∧ t<2^P.eval (n x)

theorem Work.compute (h : Work n [f] [g]) (z : Small n f) :
    ∃ (R : Type) (_ : Fintype R) (k : ℕ) (M : Device R k) (P : Polynomial ℕ),
      Computes M P n f g := by
  obtain ⟨p,b,q,w⟩ := h
  obtain ⟨L,v⟩ := (q.add z).add (.const 1)
  let N := Fintype.card ↥(Locations p)
  let P := L + (C N + L*C (width p+1))
  refine ⟨↥(Locations p),inferInstance,width p,compile p,P,fun x => ?_⟩
  have r : b x+f x+1 ≤ 2^L.eval (n x) := v x
  have e := ((w x).mono (Nat.le_add_right _ (f x))).full (Nat.le_add_left ..)
  obtain ⟨t,j⟩ := e
  have a := compiled_halt p [g x]
  have u := j.expTime a (show b x+f x < 2^L.eval (n x) from r)
  have o : P.eval (n x) = L.eval (n x)+(N+L.eval (n x)*(width p+1)) := by
    simp [P]
  refine ⟨t,pos p [] [g x],j.mono ?_,a,rfl,u.trans_le ?_⟩
  · have y := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show L.eval (n x)≤P.eval (n x) by rw [o];omega)
    omega
  apply Nat.pow_le_pow_right (by decide)
  rw [o]
  exact Nat.le_add_left ..

end Bit

end WilliamsSSE.Paper.Machine
end
