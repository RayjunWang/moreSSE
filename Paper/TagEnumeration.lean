import Paper.Funded
import Paper.CycleName

/-! # Extracting an orbit transversal from marked loops and the census -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay Bridge Phase
open Signed (Mat)
open Orbits Periods Equiv Finset
open scoped Fin.CommRing Fin.NatCast
variable {I : Type} {m N : ℕ}
  {A : Mat m m} {L : I → Z} {z : Z}
open Detection
variable {δ ε : I → ℕ} {σ τ : Perm I} {u v : Self N A}

variable {R : Type} {G : Matrix (Option I ⊕ R) (Option I ⊕ R) ℕ}
    {e : Fin m ≃ Option I ⊕ R}

def Available (N : ℕ) (A : Mat m m) (L : I → Z) : Prop :=
  ∀ i : Fin N, ∃ b : (W A i).Base ↪ I, ∀ t, L (b t) = (Polynomial.X:Z)^(i.val+1)

def Located (e : Fin m ≃ Option I ⊕ R) (a : Tags N (number G e) L) : Prop :=
  ∀ i t, ∀ x : Exact (i.val+1) (number G e),
    site e x.val 0 = .inl (some (a.mark i t)) → x = a.point i t

theorem first_site {d : ℕ} [NeZero d] (x : Exact d (number G e)) (t : Fin d) :
    site e ((wheel d (number G e)).move x t).val 0 = site e x.val t := by
  change e (x.val.val (0+t)).1 = _
  rw [zero_add]
  rfl

theorem distinguish {d : ℕ} [NeZero d] {x y : Exact d (number G e)} {j : I}
    (p : ∀ l, l ≠ 0 → ∃ r, site e x.val l = .inr r)
    (q : site e y.val 0 = .inl (some j))
    (a : (wheel d (number G e)).origin x = (wheel d (number G e)).origin y) :
    x = y := by
  let w := wheel d (number G e)
  let t := w.phase y - w.phase x
  have u : w.move x t = y := shift_to a
  have l : t = 0 := by
    by_contra hn
    obtain ⟨r,b⟩ := p t hn
    rw [← first_site,show (wheel d (number G e)).move x t = y from u,q] at b
    contradiction
  rwa [l,w.start] at u

theorem enumerate_tags (h : Available N (number G e) L)
    (c : ∀ i : Fin N, ∀ j, L j = (Polynomial.X : Z)^(i.val+1) →
      ∃ x : Exact (i.val+1) (number G e), site e x.val 0 = .inl (some j) ∧
        ∀ l, l ≠ 0 → ∃ r, site e x.val l = .inr r) :
    ∃ a : Tags N (number G e) L, Located e a := by
  choose b pow using h
  let X := number G e
  choose x s r using fun (i : Fin N) (t : (W X i).Base) => c i _ (pow i t)
  let f (i : Fin N) (t : (W X i).Base) := (W X i).origin (x i t)
  have inj (i) : Function.Injective (f i) := by
    intro t v a
    have y := distinguish (r i t) (s i v) a
    have u := s i t
    rw [y,s] at u
    exact (b i).injective (Option.some.inj (Sum.inl.inj u.symm))
  let g (i : Fin N) := Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (inj i))
  let a : Tags N X L := {
    mark := fun i t => b i ((g i).symm t)
    point := fun i t => x i ((g i).symm t)
    inj := fun i => (b i).injective.comp (g i).symm.injective
    power := fun i t => pow i _
    origin := fun i t => (g i).apply_symm_apply t }
  refine ⟨a,?_⟩
  intro i t y u
  let v := (W X i).origin y
  have z := distinguish (r i ((g i).symm v)) u (show (W X i).origin (a.point i v) = v from a.origin i v)
  rw [← z,s] at u
  have eq := (a.inj i) (show a.mark i v = a.mark i t from Option.some.inj (Sum.inl.inj u))
  exact z.symm.trans (congrArg (a.point i) eq)

end WilliamsSSE.Paper.Decoration
end
