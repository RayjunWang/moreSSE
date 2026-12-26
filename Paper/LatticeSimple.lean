import Paper.LatticeInvariant

/-! # The commuting algebra acting on a simple quotient has no zero divisors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

variable {R : Type} [CommRing R] {X : End ℤ M}

theorem ker_closed {A : End ℤ M} (h : X*A=A*X)
    {x : M} (q : x ∈ LinearMap.ker X) : A x ∈ LinearMap.ker X := by
  rw [LinearMap.mem_ker] at q ⊢
  rw [← Module.End.mul_apply,h,Module.End.mul_apply,q,map_zero]

theorem Simple.injective (s : Simple a) (h : X*a.A=a.A*X) (u : X*a.U=a.U*X)
    (v : X*a.V=a.V*X) (b : X≠0) : Function.Injective X := by
  rcases s (LinearMap.ker X) ⟨fun _ => ker_closed h,fun _ => ker_closed u,
    fun _ => ker_closed v⟩ with r|r
  · exact LinearMap.ker_eq_bot.mp r
  exact (b (LinearMap.ker_eq_top.mp r)).elim

theorem Simple.domain (s : Simple a) (f : R →+* End ℤ M) (h : Function.Injective f)
    (x y z : R) (t : f x=a.A) (u : f y=a.U) (v : f z=a.V) : NoZeroDivisors R := by
  refine ⟨?_⟩
  intro m n e
  by_cases w : m=0
  · exact Or.inl w
  right
  have same (i : R) : f m*f i=f i*f m := by rw [← map_mul,mul_comm, map_mul]
  have b := s.injective (t ▸ same x) (u ▸ same y) (v ▸ same z)
    (fun q : f m=0 => w (h (q.trans (map_zero f).symm)))
  apply h
  rw [map_zero]
  apply LinearMap.ext
  intro p
  apply b
  rw [LinearMap.zero_apply,map_zero,← Module.End.mul_apply,← map_mul,e,map_zero,LinearMap.zero_apply]

def letters (a : System M k) : Set (End ℤ M) := {a.A,a.U,a.V}

theorem letters_commute (a : System M k) :
    ∀ x ∈ letters a, ∀ y ∈ letters a, x*y=y*x := by
  have p := a.right.trans a.left.symm
  intro x h y t
  simp only [letters,Set.mem_insert_iff,Set.mem_singleton_iff] at h t
  rcases h with rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl <;>
    first | rfl | exact a.comm | exact a.rev | exact a.comm.symm | exact a.rev.symm |
      exact p | exact p.symm

end WilliamsSSE.Paper.LatticeCharacter
end
