import Paper.FibreLift

/-! # Shrinking a simultaneous elementary word by one identity slot -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fibre
open Williams Williams.Restriction Williams.Restriction.Stable Matrix
open Williams.Congruence (Displays extend)
open Williams.Stability (pad)
open Williams.Depth (Word)
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R}
variable (φ : R →+* S)

/-- One word over the fibre square is a simultaneous elementary word in R. -/
def Realizes (A B : Matrix n n R) : Prop :=
  ∃ X : Matrix n n (dbl φ), Depth.Word 1 X ∧
    (fst φ).mapMatrix X = A ∧ (snd φ).mapMatrix X = B

theorem read_corner (f : dbl φ →+* R)
    (X : Matrix (n ⊕ Unit) (n ⊕ Unit) (dbl φ))
    (A : Matrix n n R) (h : f.mapMatrix X = pad A) : f.mapMatrix (X.submatrix Sum.inl Sum.inl) = A := by
  ext i j
  exact congrArg (fun Y : Matrix (n ⊕ Unit) (n ⊕ Unit) R => Y (.inl i) (.inl j)) h

theorem shrink [IsNoetherianRing R] (hd : ringKrullDim R ≤ 2)
    (sz : 4 ≤ Fintype.card n) (h : Realizes φ (pad A) (pad B)) :
    Realizes φ A B := by
  obtain ⟨X,w,f,g⟩ := h
  let T := X.submatrix (Sum.inl : n → n ⊕ Unit) Sum.inl
  have ft : (fst φ).mapMatrix T = A := read_corner φ _ _ _ f
  have gt : (snd φ).mapMatrix T = B := read_corner φ _ _ _ g
  have eq : X = pad T := by
    have h1 : (fst φ).mapMatrix X = (fst φ).mapMatrix (pad T) := by rw [f,Transfer.pad_map,ft]
    have h2 : (snd φ).mapMatrix X = (snd φ).mapMatrix (pad T) := by rw [g,Transfer.pad_map,gt]
    apply Matrix.ext
    intro i j
    apply dbl_ext
    · exact congrArg (fun Y : Matrix (n ⊕ Unit) (n ⊕ Unit) R => Y i j) h1
    · exact congrArg (fun Y : Matrix (n ⊕ Unit) (n ⊕ Unit) R => Y i j) h2
  rw [eq] at w
  exact ⟨T,Stability.remove_one ((dbl_dim φ).trans hd) sz T w,ft,gt⟩

end WilliamsSSE.Paper.Fibre
end
