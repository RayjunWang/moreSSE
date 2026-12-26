import Paper.LocalityTrim

/-! # The comparison is invariant under common source and sink deletions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
variable {J : Type} [Fintype J] [DecidableEq J] {t : J → ℤ} {n : ℕ}
  {R : Matrix I J ℤ} {S T' : Matrix J I ℤ} {F G : Block J} {x y : J → M}
  {l : I ↪ J} {o : Fin m ≃ I} {p : Fin n ≃ J}

theorem delete_rows (f : Rows l F) (g : Rows l G) (h : Walk t F) (j : Walk t G)
    (e : Near N t F G) (u : Model (turn F) x) (v : Model (turn G) y)
    (o : Fin m ≃ I) (p : Fin n ≃ J) :
    value N p F G x y =
      value N o (F.submatrix l l) (G.submatrix l l) (x ∘ l) (y ∘ l) := by
  apply same_value (s:=t) (t:=t ∘ l) u v (expand_rows f) (cut_rows _ _)
    (expand_rows g) (cut_rows _ _) (pick_labels _ _) (pick_labels _ _)
    _ (fun _ _ => h _ _) (fun _ _ => j _ _) (fun _ _ => e _ _)
  intro i j h
  by_cases k : i = l j
  · exact congrArg t k
  simp [pick,k] at h

theorem delete_cols (f : Columns l F) (g : Columns l G) (h : Walk t F) (j : Walk t G)
    (e : Near N t F G) (u : Model (turn (F.submatrix l l)) (x ∘ l))
    (v : Model (turn (G.submatrix l l)) (y ∘ l))
    (a : ∀ j, (∀ k, l k ≠ j) → x j = 0) (b : ∀ j, (∀ k, l k ≠ j) → y j = 0)
    (o : Fin m ≃ I) (p : Fin n ≃ J) :
    value N o (F.submatrix l l) (G.submatrix l l) (x ∘ l) (y ∘ l) =
      value N p F G x y := by
  apply same_value (s:=t ∘ l) (t:=t) u v (cut_cols _ _) (expand_cols f)
    (cut_cols _ _) (expand_cols g) (put_labels a) (put_labels b)
    _ (fun _ _ => h _ _) (fun _ _ => j _ _) (fun _ _ => e _ _)
  intro i j h
  by_cases k : l i = j
  · exact congrArg t k
  simp [put,k] at h

end WilliamsSSE.Paper.Locality
end
