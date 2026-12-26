import Paper.BoundarySlots

/-! # Every relative class is the boundary of a matrix of order two -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Boundary
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence
open Williams.Congruence.Character Williams.Congruence.Slots
open Matrix Polynomial
variable {q k n : ℕ} {l : Fin n ↪ ℕ}
  {z w u v : St (Polynomial ℤ)}
  {A B C D : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
local notation "P" => Polynomial ℤ

theorem rotation (i : ℕ) : Layer.rot q i ∈ range q := by
  by_cases t : i=0
  · rw [Layer.rot,if_pos t]
    exact Subgroup.one_mem _
  rw [Symbols.rotation_symbol q i (Nat.pos_of_ne_zero t)]
  exact (range q).inv_mem (symbol _ _ _)

theorem represented (h : 0 < q) (x : Layers.relativeGroup q h) :
    x.val ∈ range q := by
  obtain ⟨v,rfl⟩ := (Layers.encode_bijective h).2 x
  let G := (range q).comap (Layers.relativeGroup q h).subtype
  change (Layers.encode h v) ∈ G
  exact G.prod_mem (fun i _ => G.pow_mem (show Layers.cycleClass h i ∈ G from rotation i.val)
    (v i).val)

/-- Both the matrix and its inverse are polynomial. No increase of
order is required for the surjectivity assertion in Lemma 3.5. -/
theorem onto (h : 0 < q) : Function.Surjective (boundary h 2) := by
  intro x
  obtain ⟨A,z,p,e⟩ := represented h x
  have d := (Transfer.change_ring (Truncation.reduce q) p).1
  have s := (projection_one _ (PolynomialCase.onto q) p).mp
    (show project (push (Truncation.reduce q) z) = 1 by rw [e]; exact x.property.1)
  let a : domain q 2 := ⟨A,d,s⟩
  refine ⟨a,Subtype.ext ?_⟩
  change (value h a).val = _
  rw [value_eq h a p,e,strip,x.property.2,map_one,inv_one,mul_one]

theorem inverse (A : domain q n) :
    ∃ B : domain q n, A * B = 1 ∧ B * A = 1 := by
  have h : A.val*A.val.adjugate = 1 := by rw [mul_adjugate,A.property.1,one_smul]
  have r : (Truncation.reduce q).mapMatrix A.val.adjugate = 1 := by
    have s := congrArg (Truncation.reduce q).mapMatrix h
    rwa [map_mul,A.property.2,one_mul,map_one] at s
  have d := congrArg Matrix.det h
  rw [det_mul,A.property.1,one_mul,det_one] at d
  refine ⟨⟨A.val.adjugate,d,r⟩,Subtype.ext h,Subtype.ext ?_⟩
  change A.val.adjugate*A.val = 1
  rw [adjugate_mul,A.property.1,one_smul]

end WilliamsSSE.Paper.Boundary
end
