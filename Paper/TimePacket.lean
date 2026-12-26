import Paper.TimeReadable

/-! # Length and uniqueness of the signed word input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.PositiveDelay Matrix Finset
open Machine.Binary
open ShortLag (digits)
namespace Route
variable {w : X → Letter} {h : ∀ x, 0<n x}

theorem stream_bound {l : ℕ} (t : Fin l → Letter) :
    digits (encode (fun i => (t i).code) 0) ≤ 432*(∑ i, (t i).size)+1 := by
  have e := (encode_bounds (fun i => (t i).code) 0).2
  rw [zero_add,mul_one] at e
  have b := sum_le_sum (s:=univ) fun i _ => Letter.cost (t i)
  rw [← mul_sum] at b
  exact digit_bound ((Nat.lt_of_succ_le e).trans_le (Nat.pow_le_pow_right (by decide)
    (by omega))) (Nat.succ_pos _)

theorem Packet.bits (z : Packet) : digits z.code ≤ 1728*z.size := by
  have e := (write_bounds z.B 1).2
  rw [show 1+1 = 2^1 by rfl,← pow_add] at e
  have r := (write_bounds z.A _).2.trans (Nat.mul_le_mul_left _ e)
  rw [← pow_add] at r
  have u := digit_bound (Nat.lt_of_succ_le r) (by omega)
  have b := digits_pair (2^z.level) (2^z.len)
  rw [digits_unary,digits_unary] at b
  have q := stream_bound z.item
  have a := digits_pair (Nat.pair (2^z.level) (2^z.len)) (encode (fun i => (z.item i).code) 0)
  unfold code size
  apply (digits_pair ..).trans
  omega

theorem Packet.cost : Tiny Packet.size (fun x => digits x.code) :=
  ((Tiny.const 1728).mul Tiny.index).mono Packet.bits

theorem fields_equal {n : ℕ} {f g : Fin n → ℕ} (e : encode f 0 = encode g 0) :
    f=g := by
  funext i
  exact (head_encode f 0 i).symm.trans ((congrArg (fun z => head (drop z i.val)) e).trans
    (head_encode g 0 i))

theorem Packet.injective : Function.Injective Packet.code := by
  rintro ⟨A,B,N,L,w⟩ ⟨A',B',N',L',w'⟩ h
  obtain ⟨u,r⟩ := unpair_eq h
  obtain ⟨a,t⟩ := write_injective (write B 1) (write B' 1) u
  obtain ⟨b,_⟩ := write_injective 1 1 t
  change A=A' at a
  change B=B' at b
  subst A' B'
  obtain ⟨p,q⟩ := unpair_eq r
  obtain ⟨x,y⟩ := unpair_eq p
  have s : N=N' := unary_eq x
  have d : L=L' := unary_eq y
  subst N' L'
  have e : w=w' := funext fun i => Letter.injective (congrFun (fields_equal q) i)
  subst w'
  rfl

end Route

end WilliamsSSE.Paper.Fast
end
