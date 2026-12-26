import Paper.RegisterBadge

/-! # Packing a polynomial number of variable-size certificates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Filter
variable {m l : X → ℕ} {r s : X → ℤ}
  {A B : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {C : ∀ x, Matrix (Fin (n x)) (Fin (l x)) ℤ}

def positions (Γ : View X) (n : X → ℕ) := Γ.after (Sigma.fst : Positions n → X)

theorem Badge.pack (p : Short Γ n) {a : Positions n → ℕ} (e : Small (positions Γ n).size a) :
    ∀ᶠ d : Badge Γ in atTop, ∀ q : Can d.view n, Can (items q) a := by
  obtain ⟨P,h⟩ := e
  let b (x : X) := 2^P.eval (Γ.size x)+1
  have r : Small Γ.size b := (Small.add (g:=fun _ => 1) ⟨P,fun _ => le_rfl⟩ (.const _))
  let s (x : X) (i : Fin (n x)) : Fin (b x) := ⟨a ⟨x,i⟩,Nat.lt_succ_of_le (h ⟨x,i⟩)⟩
  let k (x : X) := Address.pack (b x) (n x) (s x)
  have v : Small Γ.size k := (r.pow p).mono fun x => (Address.limit (s x)).le
  filter_upwards [available Γ v,available Γ r] with d t c
  intro q
  let u := origin q
  have j : Short (items q) (fun z => z.2.val) :=
    (Short.pull (d.power p) u).mono fun z => z.2.isLt.le
  exact (((t.pull u).div ((c.pull u).power (index q) j)).mod (c.pull u)).congr fun z =>
    (Address.quotient (b z.1) z.2.val (k z.1)).symm.trans (Address.read (s z.1) z.2)

theorem Badge.list (p : Short Γ n) (b : Badge (positions Γ n)) :
    ∀ᶠ c : Badge Γ in atTop, ∀ q : Can c.view n, Can (items q) b.code :=
  pack p b.small

def Badge.extract {b : Badge (positions Γ n)} {c : Badge Γ} {q : Can c.view n}
    (h : Can (items q) b.code) : Query (items q) b.view :=
  ⟨id,fun _ => rfl,h,0,fun _ => rfl⟩

theorem Brief.pack (p : Short Γ n) {z : Positions n → ℤ}
    (h : Brief (positions Γ n) z) :
    ∀ᶠ c : Badge Γ in atTop, ∀ q : Can c.view n, Signed (items q) z := by
  obtain ⟨b,t⟩ := Filter.Eventually.exists h
  filter_upwards [Badge.list p b] with c j
  exact fun q => t.pull (Badge.extract (j q))

theorem Compact.pack (p : Short Γ n) {i j : Positions n → ℕ}
    {U : ∀ z, Matrix (Fin (i z)) (Fin (j z)) ℤ} (h : Compact (positions Γ n) U) :
    ∀ᶠ c : Badge Γ in atTop, ∀ q : Can c.view n, Entries (items q) U := by
  obtain ⟨b,t⟩ := Filter.Eventually.exists h
  filter_upwards [Badge.list p b] with c k
  exact fun q => t.pull (Badge.extract (k q))

end WilliamsSSE.Paper.Machine
end
