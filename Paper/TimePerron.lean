import Paper.TimeByLength
import Paper.PerronColumn

/-! # Uniform test for the sign on a Perron row -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Perron
open Matrix Williams.PositiveDelay
open ShortLag (digits)
open Machine.Binary
open PerronTest
variable {X : Type} {Γ : View X} {m n a b : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {y : ∀ x, Fin (m x) → ℤ}

theorem positive (p : Entries Γ fun x => ints (A x)) (c : Values Γ y)
    (s : Brief Γ m) (r : Brief Γ a) (t : Brief Γ b) :
    Test Γ fun x => dotTest (A x) (y x) (a x) (b x) = true := by
  let D : Labels Γ (fun x => Fin (m x)) := ⟨m,s,fun _ => Equiv.refl _⟩
  have w : Table D (fun x => ints (A x)) := by
    intro Y Δ v i j u e
    exact p v u e
  have z : Column D y := by
    intro Y Δ v i u
    exact c v u
  have d := D.card
  have f := d.radius r.exp
  have k := d.precision (d.radBits r) (d.dotBits r t)
  have u := w.weighted (Signed.natural (w.root f k)) k.exp
  exact (u.dot z).isPositive k.exp f ((Brief.lit 2).mul d) (d.dotHeight f r.exp t.exp)

def precision (x : OrbitInput) := digits (orbitCode x)

def sign (x : OrbitInput) : ℕ :=
  if dotTest x.1.2 x.2 (precision x) (precision x) then 2
  else if dotTest x.1.2 (-x.2) (precision x) (precision x) then 0 else 1

theorem read : Can (binary orbitCode) sign := by
  have p : Can (binary orbitCode) (fun x => write x.1 (vector x.2+1)) := Can.tag
  have t := p.order (fun _ => Nat.succ_pos _)
  have a := p.square (fun _ => Nat.succ_pos _)
  have b : Can (binary orbitCode) (fun x => vector x.2) :=
    (p.skipSquare (fun _ => Nat.succ_pos _)).sub (.lit 1)
  have v := Values.decode (u:=fun x => x.2) t b
  have z : Values (binary orbitCode) (fun x => -x.2) := by
    intro Y Δ u i w
    exact (v u w).minus
  have k : Brief (binary orbitCode) precision := p.digits
  exact (positive a v t k k).ite (.lit 2) ((positive a z t k k).ite (.lit 0) (.lit 1))

theorem by_bits : Polytime precision orbitCode sign := read.compute

theorem sign_time : Polytime orbitSize orbitCode sign :=
  by_bits.rebase ((((Tiny.const 6).mul Tiny.index).add (.const 1)).mono orbit_bits)

end WilliamsSSE.Paper.Fast.Perron
end
