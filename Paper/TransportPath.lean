import Paper.TransportReindex

/-! # Reversible signed words, with both costs and the generator action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]
variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}
variable {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
  {G : Matrix (Fin l) (Fin l) ℤ} {c₀ : Fin l → M} {z z' : SG.Vector N}

open Filter

inductive Path (h : 0 < N) (M : Type) [AddCommGroup M] [Module Z M] :
    ∀ {m d : ℕ}, Matrix (Fin m) (Fin m) ℤ → Matrix (Fin d) (Fin d) ℤ →
      (Fin m → M) → (Fin d → M) → SG.Vector N → SG.Vector N → Prop
  | refl {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ} {a : Fin m → M} :
      Model (Bridge.turn B) a → Path h M B B a a 0 0
  | letter {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ)
      {a : Fin m → M} : Model (Bridge.turn (A*C)) a →
      Path h M (A*C) (C*A) a (Marks.cols a (cm A)) (Scan.total h A C) ((SG.rule N).cost A C)
  | join {m d l : ℕ} {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
      {G : Matrix (Fin l) (Fin l) ℤ} {a : Fin m → M} {b : Fin d → M} {c : Fin l → M}
      {u v w z : SG.Vector N} :
      Path h M B F a b u w → Path h M F G b c v z → Path h M B G a c (u+v) (w+z)
  | inv {m d : ℕ} {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
      {a : Fin m → M} {b : Fin d → M} {u w : SG.Vector N} :
      Path h M B F a b u w → Path h M F B b a (-u) (-w)

theorem Path.models (p : Path h M B F a₀ b₀ v w) :
    Model (Bridge.turn B) a₀ ∧ Model (Bridge.turn F) b₀ := by
  induction p with
  | refl u => exact ⟨u,u⟩
  | letter A C u => exact ⟨u,model_swap u⟩
  | join _ _ x y => exact ⟨x.1,y.2⟩
  | inv _ x => exact x.symm

theorem Path.sg (p : Path h M B F a₀ b₀ v w) :
    Bridge.price (SG.rule N) B F a₀ b₀=w := by
  induction p with
  | refl u => exact price_refl _ u
  | letter A C u => exact (Charge.step _ _ _ _).price_eq u
  | join p q x y =>
    rw [price_add _ p.models.1 p.models.2 q.models.2,x,y]
  | inv p x => rw [price_neg _ p.models.1 p.models.2,x]

theorem Path.chain (h : 0 < N) {L : Matrix (Fin m) (Fin d) ℤ}
    (u : Signed.Chain (SG.rule N) B F L w) (x : Model (Bridge.turn B) a₀) :
    ∃ v, Path h M B F a₀ (Marks.cols a₀ (cm L)) v w := by
  induction u with
  | nil =>
    rw [Delay.cols_one]
    exact ⟨0,.refl x⟩
  | cons A C u ih =>
    obtain ⟨v,t⟩ := ih (model_swap x)
    rw [cm_mul,cols_mul]
    exact ⟨_,.join (.letter A C x) t⟩

end WilliamsSSE.Paper.Transport
end
