import Paper.BinaryReader

/-! # Strong shift equivalence on explicitly encoded binary inputs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
open ShortLag (digits)
namespace Binary
variable {m k l i j : ℕ} {A B : WilliamsSSE.Square}

theorem data {D : X → WilliamsSSE.Square} {t : X → ℕ}
    (p : Can Γ (fun x => write (D x) (t x))) (z : Can Γ Γ.size)
    (h : ∀ x, ShortLag.size (D x) ≤ Γ.size x) : Data Γ (fun x => (D x).2) Γ.size :=
  ⟨order_access p, Short.index.mono (fun x =>
    (Fintype.card_fin _).symm.trans_le ((ShortLag.order _).trans (h x))),
   z, Short.index, values p, fun x => ShortLag.input (h x)⟩

theorem polynomial_space : PSPACE input (fun x => WilliamsSSE.SSE x.1 x.2) := by
  have p : Can input code := Can.tag
  have z : Can input input.size := (head_access p).congr fun _ => head_push ..
  have a : Can input (fun x => write x.1 (write x.2 1)) :=
    (tail_access p).congr fun _ => tail_push ..
  have b : Can input (fun x => write x.2 1) := skip_access (D:=Prod.fst) a
  exact (explicit_test z
    (data (D:=Prod.fst) a z (fun _ => Nat.le_add_right _ _))
    (data (D:=Prod.snd) b z (fun _ => Nat.le_add_left _ _))).space

/-- A single deterministic program works for all pairs, including empty matrices. -/
theorem decision :
    ∃ u : Term, ∃ P : Polynomial ℕ, ∀ A B : WilliamsSSE.Square, ∃ y,
      Measures u (ShortLag.size A+ShortLag.size B) (code (A,B)) y P ∧
        (WilliamsSSE.SSE A B ↔ y=0) := by
  obtain ⟨u,P,h⟩ := polynomial_space.decision (fun _ => rfl)
  exact ⟨u,P,fun A B => h (A,B)⟩

end Binary

end WilliamsSSE.Paper.Machine
end
