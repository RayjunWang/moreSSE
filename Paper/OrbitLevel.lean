import Paper.OrbitUniform

/-! # The local criterion at a fixed return and residue -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset Perron
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}
variable {y : I → ℤ}
open _root_.WilliamsSSE.Paper.Oscillation
open WilliamsSSE.Paper.Forms (Fits)
variable {R : ℝ} {u v : ClassAt (A^p) i → ℝ} {j' : ClassAt (A^p) i}

theorem Input.local_result (h : Input A y a b) (x : Below A y i N)
    (g : Return A i p) (s : t < p) (w : Normal (inside (A^p) i) R u v j') :
    let f := phaseAt (A^p) (shifted A y t) (Subtype.val : ClassAt (A^p) i → I)
    let Q := Accept (A^p) (shifted A y t) Subtype.val u R
    (Q ↔ EventuallyNonnegative f) ∧
    (Q → ∀ n ≥ stage (Fintype.card I) a b * (N+1), 0 ≤ f n) := by
  let d := Fintype.card I
  let e := Fintype.card (ClassAt (A^p) i)
  have c : e ≤ d := class_card _ _
  have V : Fits (2^parameter d a b) (parameter d a b) := le_rfl
  have l := wide g.2.1 h.mat
  have f := shifted_size (s.le.trans g.2.1) h.mat h.vec
  have u' := phase_complete w (h.returned g) (positive_inside g.2.2) (h.powered g)
    l f V (parameter_bound c a b) (x.subsequence g.1 t)
  exact ⟨u'.1,fun z n j => u'.2 z n ((finish_scale c _ _ _ _ _ _ _).trans j)⟩

theorem Input.level (h : Input A y a b) (x : Below A y i N)
    (g : Return A i p) (s : t < p) (q : Check A y i p t)
    (w : stage (Fintype.card I) a b * (N+1) ≤ n) : 0 ≤ iterateColumn A y (p*n+t) i := by
  obtain ⟨r,u,v,j,h',e⟩ := q
  have z := (h.local_result x g s h').2 e n w (anchor (A^p) i)
  change 0 ≤ iterateColumn (A^p) (shifted A y t) n i at z
  rwa [residue] at z

theorem Input.screen (h : Input A y a b) (e : EventuallyNonnegative (iterateColumn A y)) :
    Screen A y := by
  obtain ⟨N,w⟩ := e
  intro i p g t s
  obtain ⟨r,u,v,j,b⟩ := normal (return_time i) (positive_inside g.2.2)
  have x : Below A y i N := fun j _ n h => w n h j
  refine ⟨r,u,v,j,b,(h.local_result x g s b).1.mpr ⟨N,?_⟩⟩
  intro n hn j
  change 0 ≤ iterateColumn (A^p) (shifted A y t) n j.val
  rw [residue]
  exact w _ (hn.trans ((Nat.le_mul_of_pos_left _ g.1).trans (Nat.le_add_right _ _))) _

end WilliamsSSE.Paper.Orbit
end
