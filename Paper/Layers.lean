import SSE

/-!
# Exact size of the relative Steinberg kernel

The upper bound in the core development comes from generation in each
layer. For the reverse inequality, raise a relation by successively
adding higher rotations, then apply the cycle calculation to a padded
identity. A higher rotation cannot affect the original coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Layers
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.Congruence
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Polynomial Matrix Filter
variable {l k N j : ℕ}

theorem identity_relative (k : ℕ) (hk : 0 < k) :
    (identityLift k (z:=1) (map_one _)).relative hk = 1 := by
  simp [Lifts.relative,strip,Lifts.raw,identityLift,Character.comparison]

theorem identity_based : Elementary.layer trivialMatrix 0 = 1 := by
  simp [trivialMatrix,Elementary.layer_one]

theorem zero_reading (h : N < k) (d : Digits 1 l)
    (e : combine (k+k) 1 l d = 1) : amount N l d = 0 := by
  have hk : 0 < k+k := by omega
  have v := canonical trivialMatrix
  have a : trivialMatrix.det.coeff 0 = 1 := by simp [trivialMatrix]
  let t := identityLift (k+k) (z:=1) (map_one _)
  have w := Rotation.pad t (by simp) hk a v d (by
    rw [e,mul_one]
    exact identity_relative (k+k) hk)
  obtain ⟨H,⟨m,o,y⟩,p⟩ := ((paid_refl N identity_based v).and
    (price_formula h identity_based identity_based v v w)).exists
  have z := p o
  rwa [y,zero_add] at z

theorem raise_relation (d : Digits 1 l) (h : combine (1+l) 1 l d = 1)
    (k : ℕ) :
    ∃ x : Digits 1 (l+k), combine (1+(l+k)) 1 (l+k) x = 1 ∧
      amount (1+l) (l+k) x = amount (1+l) l d := by
  induction k with
  | zero => exact ⟨d,h,rfl⟩
  | succ k ih =>
    obtain ⟨x,hx,hv⟩ := ih
    let i := 1+(l+k)
    let w := combine (i+1) 1 (l+k) x
    have hp : project w = 1 := (combine_relative (by omega) 1 (l+k) x).1
    have he : push (downgrade (Nat.le_succ i)) w = 1 :=
      (combine_push _ _ _ x).trans hx
    have hi : 0 < i := by omega
    obtain ⟨u,hu⟩ := one_layer i hi (z:=w⁻¹)
      (by rw [map_inv,hp,inv_one]) (by rw [map_inv,he,inv_one])
    refine ⟨(u,x),?_,?_⟩
    · change rot (i+1) i ^ u.val * w = 1
      rw [rot_top _ hi,hu,inv_mul_cancel]
    · change SG.rotation (1+l) (i+1) u + amount (1+l) (l+k) x = _
      rw [SG.outside _ _ (by omega),AddMonoidHom.zero_apply,zero_add,hv]

theorem no_relation {d : Digits 1 l} (h : combine (1+l) 1 l d = 1) :
    Above (1+l) l d := by
  let k := 1+l+1
  have hlt : 1+l < k := by omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 1+l ≤ k+k by omega)
  obtain ⟨x,hx,he⟩ := raise_relation d h s
  apply detect
  rw [← he]
  apply zero_reading hlt
  rw [hs,Nat.add_assoc]
  exact hx

def blank : (l : ℕ) → Digits 1 l
  | 0 => ()
  | l+1 => (0,blank l)

theorem combine_blank (N l : ℕ) : combine N 1 l (blank l) = 1 := by
  induction l with
  | zero => rfl
  | succ l ih => simp [combine,blank,ih]

theorem top_order (j : ℕ) (hj : 0 < j) (v : Fin (j+1)) (h : generator j ^ v.val = 1) :
    v = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  let d : Digits 1 (l+1) := (v,blank l)
  have h0 : combine (1+(l+1)) 1 (l+1) d = 1 := by
    change rot (1+l+1) (1+l) ^ v.val * combine (1+l+1) 1 l (blank l) = 1
    rw [rot_top _ hj,h,combine_blank,mul_one]
  exact (show (1+l+1 ≤ 1+(l+1) → v = 0) ∧ Above (1+(l+1)) l (blank l)
    from no_relation h0).1 le_rfl

theorem top_injective (j : ℕ) (hj : 0 < j) :
    Function.Injective (fun v : Fin (j+1) => generator j ^ v.val) := by
  have h (a b : Fin (j+1)) (hab : a.val ≤ b.val)
      (he : generator j ^ a.val = generator j ^ b.val) : a = b := by
    let u : Fin (j+1) := ⟨b.val-a.val,by omega⟩
    have hv : generator j ^ u.val = 1 := by
      apply mul_left_cancel (a:=generator j ^ a.val)
      rw [← pow_add,show a.val+u.val=b.val from Nat.add_sub_of_le hab,he,mul_one]
    have hu := congrArg Fin.val (top_order j hj u hv)
    change b.val - a.val = 0 at hu
    exact Fin.ext (by omega)
  intro a b e
  rcases Nat.le_total a.val b.val with hh|hh
  · exact h _ _ hh e
  · exact (h _ _ hh e.symm).symm

theorem unique_digits (lo k : ℕ) (hl : 0 < lo) :
    Function.Injective (combine (lo+k) lo k) := by
  induction k with
  | zero =>
    intro a b _
    exact @Subsingleton.elim Unit _ a b
  | succ k ih =>
    rintro ⟨m,a⟩ ⟨n,b⟩ e
    change rot (lo+k+1) (lo+k) ^ m.val * combine (lo+k+1) lo k a =
      rot (lo+k+1) (lo+k) ^ n.val * combine (lo+k+1) lo k b at e
    rw [rot_top _ (by omega)] at e
    have v := congrArg (push (downgrade (Nat.le_succ (lo+k)))) e
    simp only [map_mul,map_pow,g_downgrade,one_pow,one_mul,combine_push] at v
    have x := ih v
    subst b
    have y : m=n := top_injective (lo+k) (by omega) (mul_right_cancel e)
    rw [y]

theorem exact_size (j : ℕ) (hj : 0 < j) : Nat.card (Classes j hj) = j.factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  let f : Digits 1 k → Classes (1+k) hj :=
    fun a => ⟨combine (1+k) 1 k a,combine_relative hj 1 k a⟩
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a,e⟩ := all_rotations k x.2
    exact ⟨a, Subtype.ext e⟩
  have hi : Function.Injective f := fun _ _ e =>
    unique_digits 1 k (by decide) (congrArg Subtype.val e)
  have h := digits_card 1 k
  rw [Nat.factorial_one,mul_one] at h
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans h

end WilliamsSSE.Paper.Layers
end
