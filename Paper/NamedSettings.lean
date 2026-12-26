import Paper.NamedEnumerate

/-! # Effective horizons for the automorphism group and a base lag -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Williams.LagSearch
variable {K : ℕ}

theorem ready (a : PrimitiveGraph A) :
    Linear.Ready A A (settings A).1 (settings A).2.1 (settings A).2.2 := by
  let p : Checks.Input := ((m,Checks.flatten A),(m,Checks.flatten A))
  have y : decode p.1=⟨m,A⟩ := by simp [decode,p,Checks.rectangle_flatten]
  have c : Components.Recurrent A := by
    obtain ⟨_,k,h,t⟩ := a
    exact fun i => ⟨k,h,t i i⟩
  have u : Components.Recurrent (decode p.1).2 := by rw [y];exact c
  have l := Linear.arithmetic p u u
  change Linear.Ready (decode p.1).2 (decode p.1).2
    (settings A).1 (settings A).2.1 (settings A).2.2 at l
  rw [y] at l
  exact l

theorem across (p : Occurs A B N v) :
    ∃ (x : Box (limit A B (distance A B))) (y : Box (limit B A (distance A B))),
      Lag A B (value x) (value y) (distance A B+(distance A B+distance A B)) := by
  obtain ⟨e,h,_⟩ := p
  obtain ⟨w,_⟩ := h.representative
  have t := w.lag.delay 1
  have g : ShiftEquivalent ⟨m,A⟩ ⟨n,B⟩ :=
    ⟨1+w.k,by omega,_,_,t.left,t.right.symm,t.first,t.last⟩
  have r : shiftTest A B (distance A B)=true :=
    (ShortLag.shift ⟨m,A⟩ ⟨n,B⟩).mpr g
  obtain ⟨x,y,o,_⟩ := (search_iff _).mp r
  exact ⟨x,y,o⟩

end WilliamsSSE.Paper.Named
end
