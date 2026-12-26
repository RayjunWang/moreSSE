import SSE

/-! # Fixed names and displacements on the reference presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Phase
open Williams Williams.Rounding Williams.Crossing Matrix
open Williams.Subdivision Williams.Action Williams.Rounding.Hub Bridge
open Williams.PositiveDelay Signed
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M : Type} [AddCommGroup M] [Module Z M]
  {m n l N H : ℕ} {A : Mat m m} {B : Mat n n}
  {u : Fin m → M} {u' : Fin n → M}

open Delay Detection Stack Filter
variable {T : Type} [AddCommGroup T] [Module Z T]
  {P : Matrix I I Z} {g f a : I → M}
  {v w : SG.Vector N}
open Polynomial Equiv
variable {L₀ : I → Z} {z : Z} {x : Slots I → M}
  {δ ε : I → ℕ} {σ τ : Perm I}
def Booked (L₀ : I → Z) (z : Z) (δ : I → ℕ) (σ : Perm I) (v : SG.Vector N) :=
  Small N L₀ δ ∧ L₀ ∘ σ = L₀ ∧
    ∀ {M : Type} [_a : AddCommGroup M] [_m : Module Z M] {x : Slots I → M},
      Model (refMat L₀ z) x →
        Model (refMat L₀ z) (effect δ σ x) ∧ Represents N (refMat L₀ z) (effect δ σ x) x v

variable (c : Elementary.layer (refMat L₀ z) 0 = 1)
include c

theorem book (r : Small N L₀ δ) (e : L₀ ∘ σ = L₀) (d : Model (refMat L₀ z) x)
    (u : Model (refMat L₀ z) (effect δ σ x))
    (q : Represents N (refMat L₀ z) (effect δ σ x) x v) : Booked L₀ z δ σ v := by
  refine ⟨r,e,?_⟩
  intro T _ _ y t
  obtain ⟨φ,rfl,b⟩ := transfer_names d t
  rw [← move_effect]
  exact ⟨names_model u b,move_bill u d c b q⟩

theorem Booked.zero (N : ℕ) : Booked L₀ z (fun _ => 0) 1 (0 : SG.Vector N) := by
  refine ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),rfl,?_⟩
  intro M _ _ x m
  have l : effect (fun _ => 0) 1 x = x := by
    funext i
    rcases i with i|⟨⟩
    · change (X:Z)^0 • x (.inl i) = _
      simp
    rfl
  rw [l]
  exact ⟨m,pay_zero N m c⟩

theorem Booked.add (p : Booked L₀ z δ σ v) (q : Booked L₀ z ε τ w) :
    Booked L₀ z (δ + ε ∘ σ.symm) (τ.trans σ) (v+w) := by
  obtain ⟨r,s,h⟩ := p
  obtain ⟨u,t,l⟩ := q
  refine ⟨r.add u s,?_,?_⟩
  · exact (congrArg (fun f => f ∘ τ) s).trans t
  intro T _ _ y b
  obtain ⟨a,j⟩ := h b
  obtain ⟨d,i⟩ := l a
  have g : effect (δ + ε ∘ σ.symm) (τ.trans σ) y = effect ε τ (effect δ σ y) :=
    by
      change _ = roll ε (effect δ σ y) ∘ liftPerm τ
      rw [← effect_add]
      funext i
      cases i <;> rfl
  rw [g]
  rw [add_comm v w]
  exact ⟨d,pay_add d a b c i j⟩

variable {i j : I} {d : ℕ}
  {Q : Matrix (Fin 2) (Fin 2) Z} {b t : Fin 2 → T}
omit c in
theorem book_pair (e : J ⊕ Fin 2 ≃ Slots I)
    (u : ∀ i, (fullList L₀ z i).coeff 0 = 0)
    (eq : (Joint.diagBlock (diagonalList (fullList L₀ z ∘ e ∘ Sum.inl)) Q).submatrix
      e.symm e.symm = diagonalList (fullList L₀ z))
    (c : Elementary.layer Q 0 = 1) (g : Model Q t) (h : Model Q b)
    (q : Represents N Q t b v) (a : Small N L₀ δ) (l : L₀ ∘ σ = L₀)
    (act : ∀ {M : Type} [AddCommGroup M] [Module Z M] (f : J → M),
      Joint.combine f t ∘ e.symm = effect δ σ (Joint.combine f b ∘ e.symm)) :
    Booked L₀ z δ σ v := by
  have r := based_list u
  rw [diag_identity] at eq r
  let P := diagonalList (fullList L₀ z ∘ e ∘ Sum.inl)
  have m := canonical P
  have o := (Joint.model m h).renumber e.symm
  have p := (Joint.model m g).renumber e.symm
  have y := Detection.rename e.symm (prepend (based_list (L₀ := fullList L₀ z ∘ e ∘ Sum.inl)
    (fun _ => u _)) m c g h q)
  change (Joint.diagBlock P Q).submatrix e.symm e.symm = _ at eq
  rw [eq] at o p y
  rw [act] at p y
  exact book r a l o p y

omit c in
theorem book_spin (u : ∀ a, (fullList L₀ z a).coeff 0 = 0)
    (k : d+1 ≤ N) (p : L₀ i = X^(d+1)) (q : L₀ j = 0) (y : Fin (d+1)) :
    Booked L₀ z (Phase.spin i y.val) 1 (SG.rotation N (d+1) y) := by
  have r : (Sum.inl i : Slots I) ≠ .inl j := by
    intro e
    rw [Sum.inl.inj e,q] at p
    exact (pow_ne_zero _ (X_ne_zero : (X:Z) ≠ 0)) p.symm
  obtain ⟨T,e,a,b⟩ := take_two r
  obtain ⟨_⟩ := rest_finite e
  classical
  have g := canonical (Rotation.cycle d)
  have pa : fullList L₀ z (e (.inr 0)) = X^(d+1) := by rw [a];exact p
  have pb : fullList L₀ z (e (.inr 1)) = 0 := by rw [b];exact q
  refine book_pair e u (diagonal_split _ e pa pb) (Rotation.based d)
    ((Rotation.pair g y.val).source g) g (price_clock N g y) ?_ (σ := 1) rfl
    (fun f => spin_action e a g y.val f)
  intro l h
  have m : l = i := by by_contra v;simp [Phase.spin,v] at h
  exact ⟨_,by omega,k,m ▸ p⟩

omit c in
theorem book_swap (u : ∀ a, (fullList L₀ z a).coeff 0 = 0)
    (k : d+1 ≤ N) (p : L₀ i = X^(d+1)) (q : L₀ j = X^(d+1)) (r : i ≠ j) :
    Booked L₀ z (fun _ => 0) (swap i j) (SG.sign N (d+1)) := by
  obtain ⟨T,e,a,b⟩ := take_two (show (Sum.inl i : Slots I) ≠ .inl j from
    fun h => r (Sum.inl.inj h))
  obtain ⟨_⟩ := rest_finite e
  classical
  have g := canonical (Rotation.cycle d)
  have pa : fullList L₀ z (e (.inr 0)) = X^(d+1) := by rw [a];exact p
  have pb : fullList L₀ z (e (.inr 1)) = X^(d+1) := by rw [b];exact q
  have t := Switch.pair_model g
  refine book_pair e u (split_pair _ e pa pb) (Switch.initial d)
    (names_model t Switch.bijective) t (Switch.paid g k)
    (δ := fun _ => 0) (fun _ h => False.elim (Nat.not_lt_zero _ h)) (σ := swap i j) ?_
    (fun f => switch_action e a b _ f)
  funext l
  by_cases h : l = i
  · subst l;simp [p,q]
  by_cases v : l = j
  · subst l;simp [p,q]
  exact congrArg L₀ (swap_apply_of_ne_of_ne h v)


end WilliamsSSE.Paper.Decoration
end
