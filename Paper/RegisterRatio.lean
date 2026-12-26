import Paper.RegisterCodes

/-! # Short certificates for ratios of long integers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {I J K L : X → Type} {r s : X → ℤ}
  {U V : ∀ x, Matrix (I x) (J x) ℤ} {W : ∀ x, Matrix (J x) (K x) ℤ}
variable {q u t : X → ℚ}

def Ratio (Γ : View X) (q : X → ℚ) : Prop :=
  ∃ d : X → ℤ, Brief Γ d ∧ (∀ x, d x≠0) ∧ ∃ c : X → ℤ, Brief Γ c ∧
    ∀ x, (d x:ℚ)*q x=c x

namespace Ratio

theorem congr (h : Ratio Γ q) (e : ∀ x, q x=u x) : Ratio Γ u := funext e ▸ h

theorem after (h : Ratio Γ q) (v : Y → X) : Ratio (Γ.after v) (fun y => q (v y)) := by
  obtain ⟨d,i,j,c,k,l⟩ := h
  exact ⟨_,i.after v,fun y => j (v y),_,k.after v,fun y => l (v y)⟩

theorem integer (h : Brief Γ r) : Ratio Γ (fun x => (r x : ℚ)) :=
  ⟨_,.lit 1,fun _ => one_ne_zero,_,h,by simp⟩

theorem small (b : Small Γ.size a) (w : ∀ x, ∃ z : ℤ, q x=z ∧ z.natAbs ≤ a x) :
    Ratio Γ q := by
  choose c h l using w
  exact (integer (Brief.small (b.mono l))).congr fun x => (h x).symm

theorem integral (h : Ratio Γ q) (e : ∀ x, q x=(r x:ℚ)) : Brief Γ r := by
  obtain ⟨d,i,j,c,k,l⟩ := h
  refine (k.div i).congr fun x => ?_
  have m := l x
  rw [e] at m
  have b : d x*r x=c x := by exact_mod_cast m
  rw [← b,Int.mul_ediv_cancel_left _ (j x)]

theorem floor (h : Ratio Γ q) (e : ∀ x, ∃ z : ℤ, q x=z) :
    Brief Γ (fun x => ⌊q x⌋) := by
  apply h.integral
  intro x
  obtain ⟨z,s⟩ := e x
  rw [s,Int.floor_intCast]

theorem add (h : Ratio Γ q) (p : Ratio Γ u) : Ratio Γ (fun x => q x+u x) := by
  obtain ⟨d,i,j,c,k,l⟩ := h
  obtain ⟨b,r,s,a,f,t⟩ := p
  refine ⟨_,i.mul r,fun x => mul_ne_zero (j x) (s x),_,(r.mul k).add (i.mul f),fun x => ?_⟩
  push_cast
  rw [← l,← t]
  ring

theorem mul (h : Ratio Γ q) (p : Ratio Γ u) : Ratio Γ (fun x => q x*u x) := by
  obtain ⟨d,i,j,c,k,l⟩ := h
  obtain ⟨b,r,s,a,f,t⟩ := p
  refine ⟨_,i.mul r,fun x => mul_ne_zero (j x) (s x),_,k.mul f,fun x => ?_⟩
  push_cast
  rw [← l,← t]
  ring

theorem div (h : Brief Γ r) (p : Brief Γ s) (n : ∀ x, s x ≠ 0) :
    Ratio Γ (fun x => (r x:ℚ)/s x) :=
  ⟨_,p,n,_,h,fun x => mul_div_cancel₀ _ (by exact_mod_cast n x)⟩

end Ratio

end WilliamsSSE.Paper.Machine
end
