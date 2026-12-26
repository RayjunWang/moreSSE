import Paper.PrimaryRestrict

/-! # The primary determinant is multiplicative along exact sequences -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap
variable {K M H T : Type} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup H] [Module K H]
  [AddCommGroup T] [Module K T]
  {A U : End K M} {B V : End K H} {C W : End K T}
  {f : M →ₗ[K] H} {g : H →ₗ[K] T}

variable [FiniteDimensional K M] [FiniteDimensional K H] [FiniteDimensional K T]

def piece (h : Commute A U) : End K (space A) :=
  inside (A:=A) (B:=A) (f:=U) fun x => DFunLike.congr_fun h.eq.symm x

def value (h : Commute A U) : K := LinearMap.det (piece h)

theorem Exact.product (e : Exact f g) (a : Commute A U) (b : Commute B V)
    (c : Commute C W) (p : ∀ x, f (A x)=B (f x)) (q : ∀ x, g (B x)=C (g x))
    (r : ∀ x, f (U x)=V (f x)) (s : ∀ x, g (V x)=W (g x)) :
    value b=value a*value c :=
  (e.inside p q).det (A:=piece a) (B:=piece b) (C:=piece c)
    (fun x => Subtype.ext (r x.val)) (fun x => Subtype.ext (s x.val))

theorem value_one (A : End K M) : value (Commute.one_right A)=1 := by
  have h : piece (Commute.one_right A)=1 := by rfl
  rw [value,h,map_one]

theorem value_mul (e : Commute A U) {Y : End K M} (d : Commute A Y) :
    value (e.mul_right d)=value e*value d := by
  have t : piece (e.mul_right d)=piece e*piece d := by rfl
  rw [value,t,map_mul];rfl

theorem value_pow (e : Commute A U) (i : ℕ) : value (e.pow_right i)=(value e)^i := by
  induction i with
  | zero =>
    simp only [pow_zero]
    exact value_one A
  | succ i ih =>
    simp only [pow_succ]
    exact (value_mul (e.pow_right i) e).trans (congrArg (· * value e) ih)

end WilliamsSSE.Paper.Primary
end
