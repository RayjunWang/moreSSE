import Paper.NamedTotal

/-! # Checking finite signed chains and accumulating their charges -/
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

abbrev Link := ℕ × Digits × Digits

def last (N : ℕ) (S : ZMat m m) (T : ZMat n n) (w : m=n) :
    Option (ZMat m n × SG.Vector N) :=
  if (w ▸ S : ZMat n n)=T then some (w ▸ (1 : ZMat m m),0) else none

def run (N : ℕ) (T : ZMat n n) : ∀ {m}, ZMat m m → List Link →
    Option (ZMat m n × SG.Vector N)
  | m, S, [] => if e : m=n then last N S T e else none
  | m, S, (k,p,q)::l =>
    let P := read m k p
    let Q := read k m q
    if S=P*Q then
      (run N T (Q*P) l).map (fun r => (P*r.1,cost N P Q+r.2))
    else none

theorem run_sound {l : List Link} (h : run N T S l=some (X,v)) :
    Chain (SG.rule N) S T X v := by
  induction l generalizing m v with
  | nil =>
    rw [run] at h
    split at h
    · rename_i w
      subst n
      simp [last] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact .nil _
    contradiction
  | cons t l ih =>
    obtain ⟨k,p,q⟩ := t
    simp only [run] at h
    split at h
    · rename_i e
      obtain ⟨⟨U,u⟩,w,b⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
      rw [e,cost_eq]
      exact .cons _ _ (ih w)
    contradiction

theorem run_complete (w : Chain (SG.rule N) S T X v) :
    ∃ l, run N T S l=some (X,v) := by
  induction w with
  | nil => exact ⟨[],by simp [run,last]⟩
  | @cons m k n P Q B U u _ ih =>
    obtain ⟨l,t⟩ := ih
    obtain ⟨p,e⟩ := read_onto P
    obtain ⟨q,f⟩ := read_onto Q
    exact ⟨(k,p,q)::l,by simp [run,e,f,cost_eq,t]⟩

end WilliamsSSE.Paper.Named
end
