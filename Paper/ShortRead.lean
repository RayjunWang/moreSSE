import Paper.ShortBackward

/-!
# Decoding a projected signal at all times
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

variable [NeZero d]

def node (x : Point d (graph e)) (i : Fin d) : Vertex H P := e (x.val i).1

def rawNo (x : Point d (graph e)) (i : Fin d) := (x.val i).2

theorem legal (x : Point d (graph e)) (i : Fin d) :
    rawNo x i < weight (node x i) (node x (i+1)) := x.property i

def signal (x : Point d (graph e)) (i : Fin d) : Site H (Fin n) × ℕ :=
  (site (node x i),key (node x i) (node x (i+1)) (rawNo x i))

def literal (x : Point d (graph e)) (i : Fin d) : Name n × ℕ :=
  (name (node x i),rawNo x i)

theorem progresses (x : Point d (graph e)) (i : Fin d) (v : Interior H P)
    (eq : node x (i+1) = .inr v) :
    pos (node x (i+1)) = pos (node x i)+1 := by
  have h := legal x i
  rw [eq] at h
  rw [eq,((into _ _ _).mp h).1,(previous v).1]
  rfl

theorem decode (x : Point d (graph e)) (y : Point d (graph f))
    (z : signal x = signal y) : literal x = literal y := by
  have k (i : Fin d) : site (node x i) = site (node y i) :=
    congrArg Prod.fst (congrFun z i)
  have step (i : Fin d) (h : name (node x (i+1)) = name (node y (i+1))) :
      literal x i = literal y i :=
    Prod.ext_iff.mpr (back _ _ _ _ _ _ (legal x i) (legal y i) (k i)
      (congrArg Prod.snd (congrFun z i)) h)
  have aux (p : ℕ) (i : Fin d) (s : H < pos (node x i)+p) : literal x i = literal y i := by
    induction p generalizing i with
    | zero =>
      have := bounded (node x i)
      omega
    | succ p ih =>
      apply step
      rcases eq : node x (i+1) with j|v
      · have q := k (i+1)
        rw [eq] at q
        rw [at_start _ _ q]
        rfl
      · rw [← eq]
        have w := progresses x i v eq
        exact congrArg Prod.fst (ih (i+1) (by omega))
  exact funext fun i => aux (H+1) i (by omega)

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
