import Paper.DilationTop

/-! # The four period-two orbits with two phases and two colours -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] {hn : 0 < N}

abbrev table := Fin 2 × Fin 2
def colour (u : table) (i : Fin 2) : Fin 2 := if i=0 then u.1 else u.2

def point (u : table) : Exact 2 (graph 2 2) :=
  ⟨⟨fun i => (i,(colour u i).val),fun i => by simpa [graph] using (colour u i).isLt⟩,fun t h => by
    have z := congrArg Prod.fst (h 0)
    exact (zero_add t).symm.trans z⟩

abbrev two := wheel 2 (graph 2 2)
def orbit (u : table) : Reps 2 2 2 := two.origin (point u)

theorem orbit_inj : Function.Injective orbit := by
  intro u v h
  have a := two.decode (point u)
  have b := two.decode (point v)
  have t := two.add (orbit u).val (two.phase (point u)) (two.phase (point v)-two.phase (point u))
  change two.move (orbit u).val _ = _ at a
  change two.move (orbit v).val _ = _ at b
  rw [a,add_sub_cancel,h,b] at t
  let i := two.phase (point v)-two.phase (point u)
  have q : two.move (point u) i = point v := t
  have w := congrArg (fun z : Exact 2 (graph 2 2) => (z.val.val 0).1) q
  change (0:Fin 2)+i = 0 at w
  rw [zero_add] at w
  rw [w,two.start] at q
  apply Prod.ext
  · exact Fin.ext (congrArg (fun z : Exact 2 (graph 2 2) => (z.val.val 0).2) q)
  exact Fin.ext (congrArg (fun z : Exact 2 (graph 2 2) => (z.val.val 1).2) q)

def identify : table ≃ Reps 2 2 2 := Equiv.ofBijective orbit
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨orbit_inj,by rw [first_count];simp [table]⟩)

abbrev exchange := (move 2 2 2).perm

theorem flip (u : table) : exchange (identify u) = identify u.swap := by
  have e : (move 2 2 2).e (point u) = two.move (point u.swap) 1 := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rw [Transport.apply,motion_at]
    fin_cases i <;> rfl
  exact ((move 2 2 2).origin_comm _).trans (by rw [e,two.origin_move];rfl)

theorem involution : Function.Involutive exchange := by
  intro x
  obtain ⟨u,rfl⟩ := identify.surjective x
  rw [flip,flip,Prod.swap_swap]

theorem single_exchange : swaps exchange = 1 := by
  have r := Orbits.moves exchange involution
  rw [← Equiv.sum_comp identify] at r
  simp only [flip,identify.injective.ne_iff] at r
  have t : ∑ u : table, mark (u.swap ≠ u) = 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    simp [mark]
  rw [t] at r
  omega

theorem swap_price (x : G) (h : x+x = 0) : Orbits.sign x exchange = x := by
  rw [sign_swaps _ h _ involution,single_exchange,one_smul]

end WilliamsSSE.Paper.Dilation
end
