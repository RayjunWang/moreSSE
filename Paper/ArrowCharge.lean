import Paper.ArrowGenerators

/-!
# Charges with specified normalizers as actual elements of the relative kernel
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PresentationArrow
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence Williams.Congruence.Slots
open WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ} {k : ℕ}
  {P Q T : Matrix I I Z}

structure Frame (k : ℕ) (e : I ↪ ℕ) (P : Matrix I I Z) where
  W : St (RingAt k)
  block : Preserves e W ((Truncation.reduce k).mapMatrix P)

def Frame.Matches (x : Frame k e P) (y : Frame k e Q) : Prop :=
  ∀ i, (∀ j, e j ≠ i) → ∀ f, project x.W f i = project y.W f i

theorem Frame.refl (x : Frame k e P) : x.Matches x := fun _ _ _ => rfl

theorem Frame.Matches.trans {x : Frame k e P} {y : Frame k e Q} {z : Frame k e T}
    (s : x.Matches y) (r : y.Matches z) : x.Matches z :=
  fun i a f => (s i a f).trans (r i a f)

namespace Arrow
variable {x : Frame k e P} {y : Frame k e Q}

theorem central (a : Arrow e P Q) (s : x.Matches y) :
    project (Character.comparison (Truncation.reduce k) x.W y.W a.u a.v) = 1 :=
  Character.kernel _ (PolynomialCase.onto _) x.block y.block s a.left a.right a.relation

def charge (a : Arrow e P Q) (h : 0 < k) (s : x.Matches y) : Obstruction.Kernel h :=
  Additive.ofMul ⟨Character.omega (Truncation.reduce k) (aug h) x.W y.W a.u a.v,
    strip_relative (aug h) (a.central s)⟩

theorem invariant (a b : Arrow e P Q) (h : 0 < k) (s : x.Matches y)
    (hn : Q.det ≠ 0) (same : a.iso = b.iso) : a.charge h s = b.charge h s := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact (Character.invariant (Truncation.reduce k) (PolynomialCase.onto k) (aug h)
    (Detection.constant h) x.block y.block s hn a.det_left b.det_left
    a.left a.right b.left b.right a.relation b.relation (a.columns b same)).symm

end Arrow

end WilliamsSSE.Paper.PresentationArrow
end
