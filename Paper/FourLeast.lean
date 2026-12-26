import Paper.FourProduct

/-! # Global minimality for an arbitrary natural delay in the example -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Four
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)

theorem minimal_length {d : ℕ} {v : WilliamsSSE.Word}
    (p : Delay.Prescribes A₀ B₀ (ints R₀) d v) : word.length ≤ v.length := by
  obtain ⟨z,a,b⟩ := p
  have e : z.1 = R₀ * B₀ ^ d := by
    rw [Delay.desired,← ints_pow,← ints_mul] at b
    ext i j
    have s := congrArg (fun M => M i j) b
    simpa using s
  have q := (inspect_ok a).2
  rw [e] at q
  exact lower q

theorem shortest :
    IsLeast {k | ∃ d v, Delay.Prescribes A₀ B₀ (ints R₀) d v ∧ v.length = k} 3 ∧
    IsLeast {d | ∃ v, Delay.Prescribes A₀ B₀ (ints R₀) d v ∧ v.length = 3} 0 := by
  have p := example_valid.2.2
  exact ⟨⟨⟨0,word,p,rfl⟩,fun _ ⟨_,_,q,e⟩ => e ▸ minimal_length q⟩,
    ⟨⟨word,p,rfl⟩,fun _ _ => Nat.zero_le _⟩⟩

end WilliamsSSE.Paper.Words.Four
end
