import Paper.Layers
import Mathlib.GroupTheory.OrderOfElement

/-!
# The exact orders of the lifted rotations

A full turn of the cycle acts identically on its module. Placing an
identity summand beside it provides enough slots for the depth lemma.
Reduction to its first visible layer proves the reverse divisibility.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Layers
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.Congruence
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Polynomial Matrix Filter
variable {l k N j : ℕ}

theorem full_turn {M : Type} [AddCommGroup M] [Module Z M] {g : Fin 2 → M}
    (h : Model (cycle j) g) : (X:Z)^(j+1) • g = g := by
  have ht := Rotation.returns h
  rw [sub_smul,one_smul,sub_eq_zero] at ht
  funext i
  rw [Pi.smul_apply]
  fin_cases i
  · rw [pow_succ']
    exact ht.symm
  · simp [Rotation.zero_one h]

theorem rotation_power (N j : ℕ) (hj : 0 < j) : rot N j ^ (j+1) = 1 := by
  let k := N+1
  let t := identityLift (k+k) (z:=1) (map_one _)
  let p := canonical (cycle j)
  let v := Rotation.lift p (k+k) (j+1)
  let a := identity_based
  let b : Elementary.layer (cycle j) 0 = 1 := Rotation.based j
  let r := Joint.model (canonical trivialMatrix) p
  have ha := based_sum a b
  have hv := (Rotation.pair p (j+1)).source p
  have hr := Joint.model (canonical trivialMatrix) hv
  have he : Paid N (Joint.diagBlock trivialMatrix (cycle j))
      (Joint.diagBlock trivialMatrix (cycle j))
      (Joint.combine (generators trivialMatrix) ((X:Z)^(j+1) • generators (cycle j)))
      (Joint.combine (generators trivialMatrix) (generators (cycle j))) := by
    rw [full_turn p]
    exact paid_refl N ha r
  have hh := Detection.cut (Joint.lift t v) (by simp) (show N < k by omega)
    ha ha hr r he
  unfold t v at hh
  rw [Joint.multiply,identity_relative,one_mul,Rotation.value _ _ hj,
    map_pow,rot_push] at hh
  exact hh

theorem rotation_order {N j : ℕ} (hj : 0 < j) (hn : j+1 ≤ N) :
    orderOf (rot N j) = j+1 := by
  rw [orderOf_eq_iff (Nat.succ_pos _)]
  refine ⟨rotation_power _ _ hj,?_⟩
  intro i hi hp he
  have hh := congrArg (push (downgrade hn)) he
  rw [map_pow,rot_push,rot_top j hj,map_one] at hh
  have hu := congrArg Fin.val (top_order j hj ⟨i,hi⟩ hh)
  exact hp.ne' hu

/-- The other assertion of Proposition 18.2. Equality here is in
the stable Steinberg group itself. -/
theorem constants (N : ℕ) (hN : 0 < N)
    {u : St (Polynomial ℤ)} (e : project u = 1) :
    push (Truncation.reduce N) u = push (constant N) (push (evalRingHom 0) u) := by
  have hh := Detection.constant hN u e
  rw [strip,mul_inv_eq_one] at hh
  have ha : (aug hN).comp (Truncation.reduce N) = evalRingHom 0 := by
    apply RingHom.ext
    intro f
    rw [RingHom.comp_apply,aug_reduce,coe_evalRingHom]
  have hb : Int.castRingHom (RingAt N) = constant N := RingHom.ext_int _ _
  rw [← MonoidHom.comp_apply (push (aug hN)) (push (Truncation.reduce N)),
    push_comp,ha,hb] at hh
  exact hh

theorem full_image (N : ℕ) (hN : 0 < N) :
    (push (Truncation.reduce N)) '' {u | project u = 1} =
      (push (constant N)) '' {v | project v = 1} := by
  ext w
  constructor
  · rintro ⟨u,h,rfl⟩
    change project u = 1 at h
    exact ⟨push (evalRingHom (0:ℤ)) u,kernel_any (evalRingHom (0:ℤ)) h,
      (constants N hN h).symm⟩
  · rintro ⟨v,h,rfl⟩
    change project v = 1 at h
    let c : ℤ →+* Polynomial ℤ := C
    refine ⟨push c v,kernel_any c h,?_⟩
    rw [← MonoidHom.comp_apply (push (Truncation.reduce N)) (push c),push_comp,
      show (Truncation.reduce N).comp c = constant N from RingHom.ext_int _ _]

end WilliamsSSE.Paper.Layers
end
