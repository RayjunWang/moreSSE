import Paper.Identification

/-!
# True public inputs and auxiliary data for Section 22.8

A maximum over all words, public keys and auxiliary tapes at one length
exists without a bound on the complexity of selecting a maximizing word.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Privacy
open Rates Binding Codec Protocol Game
open scoped Classical

abbrev Given (p : Params) (u : ℕ) := Key p × Vec u

abbrev TrueCase (p : Params) (u : ℕ) :=
  {x : Given p u × Word p // statement p (Endpoint.unpack p x.1.1) x.2}

theorem inhabited (p : Params) (u : ℕ) : Nonempty (TrueCase p u) := by
  let r := (Codec.seed p).symm 0
  refine ⟨⟨((Endpoint.pair p r, 0), Enrollment.witness p r), ?_⟩⟩
  change statement p (Endpoint.unpack p (Endpoint.pair p r)) _
  rw [Endpoint.unpack_pair]
  exact key_statement p r

theorem finite_cases (p : Params) (u : ℕ) : Finite (TrueCase p u) := by
  let f : TrueCase p u → Given p u × Share p := fun a =>
    (a.val.1, encode p a.val.2 a.property.2.1)
  let g : Given p u × Share p → Given p u × Word p := fun b =>
    (b.1, readFactors b.2)
  have left (a : TrueCase p u) : g (f a) = a.val := by
    exact Prod.ext rfl (read_encode a.property.2.1)
  apply Finite.of_injective f
  intro a b h
  exact Subtype.ext ((left a).symm.trans ((congrArg g h).trans (left b)))

theorem worst (p : Params) (u : ℕ) (f : TrueCase p u → ℚ) :
    ∃ x, ∀ y, f y ≤ f x := by
  let := inhabited p u
  let := finite_cases p u
  let := Fintype.ofFinite (TrueCase p u)
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, fun y => hx y (Finset.mem_univ _)⟩

theorem statement_sse {p : Params} {P : Public p} {z : Word p} (h : statement p P z) :
    WilliamsSSE.SSE ⟨p.d, Matrix.of P.1⟩ ⟨p.d, Matrix.of P.2⟩ :=
  Chain.sse h.2

end SSEID.Circuit.Privacy
end
