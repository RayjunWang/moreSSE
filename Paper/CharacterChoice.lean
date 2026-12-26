import Paper.CharacterPath

/-!
# Total search in an enumerable relation with inhabited fibres
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

theorem select {β : Type} [Primcodable β] [Inhabited β] {R : α → β → Prop}
    (r : Semi fun z : α × β => R z.1 z.2) (h : ∀ x, ∃ y, R x y) :
    ∃ f : α → β, Computable f ∧ ∀ x, R x (f x) := by
  classical
  obtain ⟨W,hw,e⟩ := r
  let data (n : ℕ) : β × ℕ := (Encodable.decode n).getD default
  have hd : Primrec data := option_getD.comp Primrec.decode (Primrec.const _)
  let test (x : α) (n : ℕ) := W ((x,(data n).1),(data n).2)
  have p : PrimrecPred fun z : α × ℕ => test z.1 z.2 :=
    hw.comp ((fst.pair (fst.comp (hd.comp snd))).pair (snd.comp (hd.comp snd)))
  have ex (x : α) : ∃ n, test x n := by
    obtain ⟨y,hy⟩ := h x
    obtain ⟨k,hk⟩ := (e (x,y)).mp hy
    exact ⟨Encodable.encode (y,k), by simpa [test,data] using hk⟩
  have c : Computable fun x => Nat.find (ex x) :=
    Computable.find (P := test) p.computablePred ex
  exact ⟨_,(fst.comp hd).to_comp.comp c,fun x => (e (x,_)).mpr ⟨_,Nat.find_spec (ex x)⟩⟩

end WilliamsSSE.Paper.CharacterAlgorithm
end
