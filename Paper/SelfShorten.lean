import Paper.SelfBound

/-! # Shortening a signed self-map in any fixed phase matching -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}
open WilliamsSSE.Linear (endos Frame Pair tick dual forward)
variable {P : Type} [PartialOrder P] {r s : Fin m → P}
open WilliamsSSE.Linear (Dense Near seed radius radius_mono)

theorem multiply_right {T : SignedSquare m} (e : view A X = view A Z) :
    view A (X*T) = view A (Z*T) := by
  ext Y
  have h : T*Y ∈ view A X ↔ T*Y ∈ view A Z := by rw [e]
  simpa only [view,Set.mem_ofPred_eq,Matrix.mul_assoc] using h

variable [Fintype P] [Fintype E]

theorem changed_base (c : Classifier A E) (a : Frame A r q) (hq : 0 < q)
    (g : Dense a d) (n : Near A A r s q d) (p : Pair A A r s q X Z k) :
    ∃ T, Linear.Small A A r s q (size m d (Fintype.card E)) T ∧ view A T = view A X := by
  obtain ⟨T,u⟩ := n ⟨X,Z,k,p⟩
  have u' := u
  obtain ⟨j,H,f,_⟩ := u'
  let x : endos A r q := ⟨X*H,_,_,p.join f.rev⟩
  obtain ⟨y,b,e⟩ := compress c a hq g x
  refine ⟨y.val*T,Linear.Small.mul b u (Fintype.card_fin _).le,?_⟩
  rw [multiply_right e]
  change view A (X*H*T) = _
  rw [Matrix.mul_assoc,f.lag.second,← intertwine p.lag.forward,shift]

theorem eventual (ra : Recurrent A) (w : Lag A A U V k)
    (e : view A X = view A (ints U)) (r : ints A*X=X*ints A) :
    ∃ d : ℕ, Good (ints A^d * X) := by
  have h : ints V ∈ view A X := by rw [e];exact passes w
  obtain ⟨i,T,_,hT⟩ := initial_test ra h
  have j := good_ints (T*U)
  rw [ints_mul,hT,Matrix.mul_assoc,Matrix.mul_assoc,← ints_mul,w.last,ints_pow,
    ← intertwine r,← Matrix.mul_assoc,← pow_add] at j
  exact ⟨_,j⟩

end WilliamsSSE.Paper.SelfAction
end
