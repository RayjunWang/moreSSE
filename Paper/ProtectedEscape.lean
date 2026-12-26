import Paper.ParallelMarker

/-! # Escaping a finite family of constraints on binary choices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}

abbrev Bits (b : ℕ) := Fin b → Bool

def Outside (a k : ℕ) (x y : Bits b) : Prop :=
  ∀ i : Fin b, i.val < a ∨ a+k ≤ i.val → x i = y i

def put (a : ℕ) (x : Bits b) (v : Bits k) : Bits b := fun i =>
  if e : a ≤ i.val ∧ i.val < a+k then v ⟨i.val-a,by omega⟩ else x i

theorem keep {x y : Bits b} {v z : Bits k} (h : put a x v = put a y z) :
    Outside a k x y := by
  intro i u
  have q : ¬ (a ≤ i.val ∧ i.val < a+k) := by omega
  simpa [put,q] using congrFun h i

theorem inside {x y : Bits b} {v z : Bits k} (e : a+k ≤ b)
    (h : put a x v = put a y z) : v=z := by
  funext i
  have t := congrFun h ⟨a+i.val,by omega⟩
  have f : a ≤ a+i.val ∧ a+i.val < a+k := by omega
  simpa [put,f] using t

/-- For each exclusion one can recover k consecutive bits from the
others. Recording the exclusion and overwriting these bits would
compress every input if there were no admissible assignment. -/
theorem avoid {C : Type} [Fintype C] (bad : C → Bits b → Prop)
    (h : Fintype.card C < 2^k)
    (f : ∀ c, ∃ a, a+k ≤ b ∧ ∀ x y, bad c x → bad c y → Outside a k x y → x=y) :
    ∃ x, ∀ c, ¬bad c x := by
  by_contra! no
  choose g hg using no
  choose a ha u using f
  let send (p : Bits b × Bits k) := (g p.1,put (a (g p.1)) p.1 p.2)
  have inj : Injective send := by
    rintro ⟨x,v⟩ ⟨y,z⟩ e
    obtain ⟨t,w⟩ := Prod.mk.inj e
    change g x = g y at t
    change put (a (g x)) x v = put (a (g y)) y z at w
    rw [t] at w
    exact Prod.ext (u (g y) _ _ (t ▸ hg x) (hg y) (keep w)) (inside (ha _) w)
  have l := Fintype.card_le_of_injective send inj
  simp only [Fintype.card_prod,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at l
  rw [mul_comm] at l
  exact h.not_ge (Nat.le_of_mul_le_mul_right l (by positivity))

end WilliamsSSE.Paper.Protected
end
