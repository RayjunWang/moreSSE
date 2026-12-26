import Paper.ShortRead

/-!
# The literal names determine a periodic point
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Rounding.Hub Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

namespace PrivateGraph

variable {m' : ℕ} {Q : Matrix (Fin n) (Fin n) Z}
  {e : Fin m ≃ Vertex H P} {f : Fin m' ≃ Vertex H Q}


theorem injective_name : Function.Injective (name (H := H) (P := P)) := by
  rintro (i|v) (j|w) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · contradiction
  · contradiction
  have a : (v.1.1.1,v.1.1.2.val+1,v.1.2.val,v.2.val+1) =
      (w.1.1.1,w.1.1.2.val+1,w.1.2.val,w.2.val+1) := Sum.inr.inj h
  have r := congrArg Prod.fst a
  have b := congrArg Prod.snd a
  have t : v.1.1.2.val = w.1.1.2.val := Nat.succ.inj (congrArg Prod.fst b)
  have s : v.1.2.val = w.1.2.val := congrArg (fun x => x.2.1) b
  have p : v.2.val = w.2.val := Nat.succ.inj (congrArg (fun x => x.2.2) b)
  have eq : v.1.1 = w.1.1 := Prod.ext r (Fin.ext t)
  rcases v with ⟨⟨a₀,i⟩,u⟩
  rcases w with ⟨⟨b₀,j⟩,z⟩
  change a₀ = b₀ at eq
  subst b₀
  have s₁ : i = j := Fin.ext s
  subst j
  have s₂ : u = z := Fin.ext p
  subst z
  rfl

theorem injective_literal [NeZero d] :
    Function.Injective (literal (e := e) (d := d)) := by
  intro x y k
  apply Subtype.ext
  funext i
  have h := congrFun k i
  have p := congrArg Prod.fst h
  have q := congrArg Prod.snd h
  exact Prod.ext (e.injective (injective_name p)) q

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
