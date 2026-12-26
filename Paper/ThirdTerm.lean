import Paper.ThirdComposition

/-! # Individual arithmetic operations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
variable {X I : Type} {Γ Δ Φ U V : Set (X → ℤ)} {a b c m n d : ℕ}
  {f g : X → ℤ}

theorem wire (p : f ∈ Γ) : Term Γ 0 f := reuse (Set.singleton_subset_iff.mpr p)

theorem Term.binary (p : Term Γ a f) (q : Term Γ b g) (o : Op) :
    Term Γ (a+b+1) (fun x => o.eval (f x) (g x)) := by
  obtain ⟨k,Δ,d,t,e⟩ := Cost.together p q
  have x : f ∈ Δ := e (Or.inl rfl)
  have y : g ∈ Δ := e (Or.inr rfl)
  exact ⟨_,_,Nat.succ_le_succ d,t.next x y o,Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

theorem Term.add (p : Term Γ a f) (q : Term Γ b g) :
    Term Γ (a+b+1) (fun x => f x + g x) := p.binary q .add

theorem Term.sub (p : Term Γ a f) (q : Term Γ b g) :
    Term Γ (a+b+1) (fun x => f x - g x) := p.binary q .sub

theorem Term.mul (p : Term Γ a f) (q : Term Γ b g) :
    Term Γ (a+b+1) (fun x => f x * g x) := p.binary q .mul

def Constants (Γ : Set (X → ℤ)) := ∀ z : ℤ, (fun _ => z) ∈ Γ

theorem Constants.get (h : Constants Γ) (z : ℤ) : Term Γ 0 (fun _ => z) := wire (h z)

theorem Term.choose (p : Term Γ a f) (h : Constants Γ) :
    Term Γ (a+(a+0+1)+1+0+1) (fun x => Second.chooseTwo (f x)) :=
  (p.mul (p.sub (h.get 1))).binary (h.get 0) .half

theorem Term.cube (p : Term Γ 0 f) (h : Constants Γ) :
    Term Γ 4 (fun x => cubeDiv (f x)) := by
  simp only [cubeDiv,pow_succ,pow_zero,one_mul]
  exact (((p.mul p).mul p).sub p).binary (h.get 0) .third

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
