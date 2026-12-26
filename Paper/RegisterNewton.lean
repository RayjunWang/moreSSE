import Paper.RegisterIntRecur

/-! # Reading an inverse to prescribed prime power precision -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}

theorem Signed.newton (v : Can Γ p) (r : Can Γ a) (s : Signed Γ z) (t : Can Γ n)
    (h : ∀ x, (p x).Prime) (d : ∀ x, 0<a x) (e : ∀ x, n x<p x) :
    Signed Γ (fun x => lift (p x) (a x) (z x) (n x) (Nat.clog 2 (a x))) := by
  obtain ⟨b,c,y⟩ := (v.read.pow r).width
  have w := (Signed.natural v.read).pow r
  refine Signed.recur (u:=fun x => lift (p x) (a x) (z x) (n x))
    (r.clog d) (r.clog_bound d) c ?_ (Signed.natural t.read) ?_
  · intro x j _
    obtain ⟨k,l⟩ := lift_bound (h x) (d x) (e x) (z x) j
    have q : p x^a x < 2^b x := y x
    rw [← Int.natCast_pow] at l
    rw [← Int.ofNat_lt,Int.natAbs_of_nonneg k]
    exact l.trans (Int.ofNat_lt.mpr q)
  intro Y Δ u l _ _ b₀
  exact (b₀.mul ((Signed.lit 2).sub ((s.pull u).mul b₀))).mod (w.pull u)

variable {Z₀ : X → ℕ → ℤ}

theorem Can.inverseStart (v : Can Γ p) (r : Read Γ m)
    (s : Signed Γ (fun x => Z₀ x (p x)))
    (h : ∀ x, (p x).Prime) (d : ∀ x, m x≠0)
    (e : ∀ x, ¬(p x:ℤ) ∣ Z₀ x (p x)) :
    Can Γ (fun x => initial (m x) (Z₀ x) (p x)) := by
  let g (x : X) (i : ℕ) := decide (((((other (m x) (p x):ℤ)*Z₀ x (p x))*i) % p x) =
    1%(p x:ℤ))
  have a := Signed.natural v.read
  have t := (Signed.natural (v.complementary r h d)).mul s
  refine v.first (S:=g) ?_ ?_
  · intro Y Δ w i q _
    have z := ((t.pull w).mul (Signed.natural q.read)).mod (a.pull w)
    exact (z.eq ((Signed.lit 1).mod (a.pull w))).congr fun _ => decide_eq_true_iff.symm
  intro x
  have q := initial_ok (d x) (h x) (e x)
  exact ⟨_,q.1,decide_eq_true q.2⟩

theorem Can.weight (v : Can Γ p) (r : Read Γ m)
    (s : Signed Γ (fun x => Z₀ x (p x)))
    (h : ∀ x, p x ∈ (m x).primeFactors)
    (e : ∀ x, ¬(p x:ℤ) ∣ Z₀ x (p x)) :
    Signed Γ (fun x => coefficient (m x) (lifted (m x) (Z₀ x)) (p x)) := by
  have q (x) := (Nat.mem_primeFactors.mp (h x)).1
  have d (x) := (Nat.mem_primeFactors.mp (h x)).2.2
  have y := Signed.natural (v.complementary r q d)
  refine y.mul (Signed.newton v (v.valuation r q d) (y.mul s) (v.inverseStart r s q d e)
    q ?_ fun x => (initial_ok (d x) (q x) (e x)).1)
  intro x
  exact ((q x).pow_dvd_iff_le_factorization (d x)).mp
    (by rw [pow_one];exact (Nat.mem_primeFactors.mp (h x)).2.1)

end WilliamsSSE.Paper.Machine
end
