import Paper.BilateralErase
import Paper.BilateralShorten

/-!
# Recoding after removal of an unused letter
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

namespace LocalPair

theorem refl (G : Graph) : LocalPair G G :=
  ⟨Code.ident G,fun _ _ w => w.zero,fun _ _ w => w.zero⟩

theorem symm (h : LocalPair G H) : LocalPair H G := by
  obtain ⟨C,f,g⟩ := h
  exact ⟨C.inv,g,f⟩

theorem trans (h : LocalPair G H) (p : LocalPair H K) : LocalPair G K := by
  obtain ⟨C,f,g⟩ := h
  obtain ⟨D,u,v⟩ := p
  exact ⟨C.comp D,f.compose u,v.compose g⟩

theorem flip (h : LocalPair G H) : LocalPair G.back H.back := by
  obtain ⟨C,f,g⟩ := h
  exact ⟨C.flip,f.flip,g.flip⟩

end LocalPair

theorem erase_code (a : G.V) (h : ¬ ∃ v, G.edge a v) : LocalPair G (erase G a) := by
  have h0 (x : G.X) (i : ℤ) : x.val i ≠ a := by
    intro e
    apply h
    exact ⟨x.val (i+1), e ▸ x.property i⟩
  let F (x : G.X) : (erase G a).X :=
    ⟨fun i => ⟨x.val i, h0 x i⟩, x.property⟩
  let B (y : (erase G a).X) : G.X := ⟨fun i => (y.val i).val, y.property⟩
  let C : Code G (erase G a) :=
    ⟨⟨F,B,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
  exact ⟨C,fun _ _ w => Subtype.ext w.zero,
    fun _ _ w => congrArg (fun p : (erase G a).V => p.val) w.zero⟩

end WilliamsSSE.Paper.Conjugacy
end
