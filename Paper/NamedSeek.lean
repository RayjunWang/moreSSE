import Paper.NamedWords

/-! # Termination of the charge search on every genuine lag pair -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open WilliamsSSE.Signed (Digits read read_onto)
variable {S : ZMat m m} {T : ZMat n n}

abbrev Ticket := ℕ × List Link

def seek (N : ℕ) (A : Mat m m) (B : Mat n n) (U : Mat m n) (i : ℕ) :
    Option (ℕ × SG.Vector N) := do
  let (k,l) ← Encodable.decode (α:=Ticket) i
  let (X,v) ← run N (ints B) (ints A) l
  if X=ints (A^k*U) then some (k,v) else none

theorem seek_sound (h : seek N A B U i=some (k,v)) :
    Chain (SG.rule N) (ints A) (ints B) (ints (A^k*U)) v := by
  obtain ⟨⟨a,l⟩,_,g⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨Y,u⟩,t,f⟩ := Option.bind_eq_some_iff.mp g
  change (if Y=ints (A^a*U) then some (a,u) else none) = some (k,v) at f
  simp at f
  obtain ⟨rfl,rfl,rfl⟩ := f
  exact run_sound t

theorem seeks (N : ℕ) (p : Lag A B U V k) :
    ∃ i, (seek N A B U i).isSome=true := by
  obtain ⟨v,j,t⟩ := SG.exists_cost N p
  obtain ⟨l,h⟩ := run_complete t
  exact ⟨Encodable.encode (α:=Ticket) (j,l),by simp [seek,h]⟩

end WilliamsSSE.Paper.Named
end
