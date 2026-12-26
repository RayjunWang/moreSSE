import Paper.FactorSymbol

/-! # Cyclic coordinates of a relative Dennis–Stein symbol -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

def Permitted (h : 0 < N) (x y : RingAt N) := aug h (x*y) = 0

theorem Permitted.symm (g : Permitted h x y) : Permitted h y x := by
  rw [Permitted,mul_comm];exact g

theorem Permitted.either : Permitted h x y ↔ aug h x = 0 ∨ aug h y = 0 := by
  rw [Permitted,map_mul,mul_eq_zero]

theorem aug_ideal (h : 0 < N) (x : RingAt N) : aug h x = 0 ↔ tau N ∣ x := by
  obtain ⟨p,rfl⟩ := (show Function.Surjective (reduce N) from Ideal.Quotient.mk_surjective) x
  constructor
  · rw [aug_reduce,← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.X_dvd_iff]
    exact map_dvd (reduce N)
  rintro ⟨u,t⟩
  rw [t,map_mul,aug_zero,zero_mul]

theorem Permitted.nil (g : Permitted h x y) : (x*y)^N=0 := by
  obtain ⟨a,e⟩ := (aug_ideal h _).mp g
  rw [e,mul_pow,tau_nil,zero_mul]

def inv (x y : RingAt N) := geometric (x*y) N

theorem Permitted.unit (g : Permitted h x y) : (1-x*y)*inv x y=1 := by
  rw [inv,geometric_one,g.nil,sub_zero]

theorem valid {u : RingAt N} (g : Permitted h x y) (e : (1-x*y)*u=1) :
    ds x y u ∈ relativeGroup N h := by
  have t := congrArg (aug h) e
  rw [map_mul,map_sub,map_one,show aug h (x*y)=0 from g,sub_zero,one_mul] at t
  refine ⟨ds_project e,?_⟩
  rw [Factorial.mapped,t]
  rcases Permitted.either.mp g with q|q
  · rw [q,Factorial.zero_left]
  rw [q,Factorial.zero_right]

open Classical in
def digit (h : 0 < N) (x y : RingAt N) : SG.Vector N :=
  if g : Permitted h x y then -Dilation.decodeCost h ⟨_,valid g g.unit⟩ else 0

theorem read {u : RingAt N} (g : Permitted h x y) (e : (1-x*y)*u=1) :
    (encode h (-digit h x y)).val = ds x y u := by
  rw [digit,dif_pos g,neg_neg,Dilation.decode_spec,reverse_unique e g.unit]

theorem ext {u v : SG.Vector N} (e : (encode h (-u)).val = (encode h (-v)).val) : u=v :=
  neg_injective ((encode_bijective h).1 (Subtype.ext e))

end WilliamsSSE.Paper.Residues
end
