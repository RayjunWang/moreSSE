import Paper.CycleFlip

/-! # The single rotation and the kernel of reduction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial Filter WilliamsSSE.Delay
variable {N k m d l : ℕ} {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]

open scoped Fin.NatCast Fin.CommRing

theorem tick {g : Fin 2 → M} (p : Model (cycle d) g)
    (h : 0 < N) {A : Matrix (Fin m) (Fin m) ℤ} {a : Fin m → M}
    (s : Model (Bridge.turn A) a) :
    (Layers.encode h (price (SG.rule N) A A ((X:Z) • a) a)).val = rot N d := by
  have e := Circuit.read N p s 1
  rw [pow_one,Nat.cast_one] at e
  rw [e,Layers.encode_rotation]
  by_cases b : d=0
  · subst d
    simp [rot]
  have t : (1 : Fin (d+1)).val = 1 := by
    change 1 % (d+1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [t,pow_one]

theorem top (h : 0 < N) {x : St (RingAt (N+1))}
    (p : Relative (aug (show 0 < N+1 by omega)) x)
    (r : push (downgrade (Nat.le_succ N)) x = 1) :
    ∃ i : Fin (N+1), x = rot (N+1) N ^ i.val := by
  have h' := Nat.succ_pos N
  obtain ⟨v,e⟩ := (Layers.encode_bijective h').2 ⟨x,p⟩
  have a : (Layers.encode h' v).val = x := congrArg Subtype.val e
  have b : SG.project (Nat.le_succ N) v = 0 := by
    apply (Layers.encode_bijective h).1
    apply Subtype.ext
    rw [← Layers.truncate h h',a,r,Layers.encode_zero]
    rfl
  let i := Fin.last N
  have g : v = SG.rotation (N+1) (N+1) (v i) := by
    funext j
    by_cases q : j = i
    · subst j
      simp [SG.rotation,i,SG.transfer]
    have q' : j.val ≠ N := fun t => q (Fin.ext t)
    have t := congrFun b ⟨j.val,by omega⟩
    change v j = 0 at t
    rw [t]
    symm
    exact dif_neg (show N+1 ≠ j.val+1 by omega)
  refine ⟨v i,?_⟩
  exact a.symm.trans ((congrArg (fun z => (Layers.encode h' z).val) g).trans
    (Layers.encode_rotation h' N (v i)))

theorem kernel (h : 0 < N) :
    orderOf (rot (N+1) N) = N+1 ∧
    push (downgrade (Nat.le_succ N)) (rot (N+1) N) = 1 ∧
    ∀ x : Layers.relativeGroup (N+1) (Nat.succ_pos N),
      push (downgrade (Nat.le_succ N)) x.val = 1 →
        ∃ i : Fin (N+1), x.val = rot (N+1) N ^ i.val := by
  refine ⟨Layers.rotation_order h le_rfl,?_,fun x => top h x.property⟩
  rw [rot_push,rot_late (by omega)]

end WilliamsSSE.Paper.Cycles
end
