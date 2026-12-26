import Paper.ColoredPath

/-! # The analytic path theorem with simultaneous observations on short points -/

set_option autoImplicit false
open WilliamsSSE.Paper.Decoration

namespace Williams
namespace Crossing
noncomputable section
open Action
open Matrix PowerSeries Rounding Filter
variable {I : Type} [Fintype I] [DecidableEq I]
variable {k d : ℕ} {r a : ℝ}
local notation "M" => Matrix I I S
local notation "G" => (Matrix I I S)ˣ
local notation "P" => Polynomial ℝ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
open scoped Topology
variable {R b : ℝ} {p q : S} {f g : ℝ → S} {A B : ℝ → Matrix I I S}
variable {u h : ℝ}
local notation "RealM" => Matrix I I ℝ
local notation "V" => I → ℝ
variable {x w : ℝ → I → ℝ} {α : ℝ}
variable {E : ℝ → Matrix I I S}
open Rounding.Hub Subdivision

theorem Pair.to_colored {num : ℕ} (early : num < k) (p : Pair h r R A B x w)
    (n : 3 ≤ Fintype.card I) (ha : 0 < α)
    {U : PM} (un : U.det = 1) (flat : Transport.Jet (2*k) U)
    (deg : ∀ i j, (U i j).natDegree ≤ d)
    (cx : Transport.CPath x) (cw : Transport.CPath w)
    (px : Transport.Bright x) (pw : Transport.Bright w)
    (col : Transport.atR r U *ᵥ x 0 = x 1)
    (row : w 1 ᵥ* Transport.atR h U = α • w 0)
    {P₁ Q : G} (left : P₁.val = castSeries U) (eqn : P₁.val * A 0 = A 1 * Q.val)
    {t : Tuning r k (Fintype.card I) (accuracy r k (Fintype.card I))}
    (cap : 24*(Numerical.scale r (Fintype.card I)^16*r^k) ≤ 1) (strict : r < 1)
    (el : Elementary k P₁) (er : Elementary k Q)
    {c : I → S} (base : Base r k t.rho c)
    (bounds : ∀ s ∈ J, Vanish (2*k) (A s - start c) ∧
      Peak r t.z (A s) ∧ High r (2*k) t.u (A s))
    (small : r^(2*(2*k)) ≤ t.margin)
    {l m l' m' : I → S} (core : Strong r (A 0) l m) (hb : 0 < b)
    {z : S} (ini : Valid (board z (A 0) (b • l) (b • m)))
    (fin : Valid (board z (A 1) l' m'))
    (h₁ : Slow k (b • l)) (h₂ : Slow k (b • m)) (h₃ : Slow k l') (h₄ : Slow k m')
    (e : Same (P₁.val *ᵥ (b • l)) l') (f : Same ((b • m) ᵥ* (Q⁻¹).val) m') :
    Anchored num id none (code (board z (A 0) (b • l) (b • m))) (code (board z (A 1) l' m')) (marks I) P₁.val := by
  have low (s : ℝ) (hs : s ∈ J) : Vanish (2*k) (A 0 - A s) := by
    have g := (bounds 0 start_in).1.sub (bounds s hs).1
    rwa [sub_sub_sub_cancel_right] at g
  obtain ⟨F,T,u,v,L⟩ := p.both n t.hk ha un flat deg cx cw px pw col row low left eqn
  have path : StartPath t (A 0) F T P₁ Q := by
    refine ⟨cap,strict,el,er,u,v,c,base,?_⟩
    intro s hs
    rw [L s hs]
    exact bounds s hs
  have last : P₁.val * A 0 * (Q⁻¹).val = A 1 := by
    rw [eqn,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
  rw [← last] at fin ⊢
  exact WilliamsSSE.Paper.Decoration.real_to_action early path n small core hb ini fin h₁ h₂ h₃ h₄ e f

end
end Crossing
end Williams

namespace Williams
namespace Crossing
noncomputable section
open Action
open Matrix PowerSeries Rounding Filter
variable {I : Type} [Fintype I] [DecidableEq I]
variable {k d : ℕ} {r a : ℝ}
local notation "M" => Matrix I I S
local notation "G" => (Matrix I I S)ˣ
local notation "P" => Polynomial ℝ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
open scoped Topology
local notation "V" => I → ℝ
local notation "W" => I → S
local notation "RealM" => Matrix I I ℝ
variable {R h b : ℝ}
variable {T : Type*} [CommRing T]
variable {u : ℝ} {p q : S} {f : ℝ → S}
variable {A B : ℝ → Matrix I I S}
variable {H K : ℝ → Matrix I I S} {x : ℝ → I → ℝ} {y : ℝ → I → S} {c : S}
variable {N : ℕ} {Y Z : Matrix I I S}
open Subdivision Rounding.Hub

theorem OnePole.to_colored {num : ℕ} (early : num < k) (v : OnePole h r R A H K x y c)
    (n : 3 ≤ Fintype.card I) (px : Transport.Bright x)
    {U : PM} (un : U.det = 1) (flat : Transport.Jet (2*k) U)
    (deg : ∀ i j, (U i j).natDegree ≤ d)
    (col : Transport.atR r U *ᵥ x 0 = x 1)
    {α : ℝ} (ha : 0 < α)
    (row : nullRow h r y 1 ᵥ* Transport.atR h U = α • nullRow h r y 0)
    {P₁ Q : G} (left : P₁.val = castSeries U) (eqn : P₁.val * A 0 = A 1 * Q.val)
    {t : Tuning r k (Fintype.card I) (accuracy r k (Fintype.card I))}
    (cap : 24*(Numerical.scale r (Fintype.card I)^16*r^k) ≤ 1) (strict : r < 1)
    (el : Elementary k P₁) (er : Elementary k Q) (tu : 0 < t.u)
    {c₀ : I → S} (base : Base r k t.rho c₀)
    (bounds : ∀ s ∈ J, Vanish (2*k) (A s - start c₀) ∧
      Peak r t.z (A s) ∧ High r (2*k) t.u (A s))
    (small : r^(2*(2*k)) ≤ t.margin)
    {l m l' m' : I → S} (core : Strong r (A 0) l m) (hb : 0 < b)
    {z : S} (ini : Valid (board z (A 0) (b • l) (b • m)))
    (fin : Valid (board z (A 1) l' m'))
    (h₁ : Slow k (b • l)) (h₂ : Slow k (b • m)) (h₃ : Slow k l') (h₄ : Slow k m')
    (e : Same (P₁.val *ᵥ (b • l)) l') (f : Same ((b • m) ᵥ* (Q⁻¹).val) m') :
    Anchored num id none (code (board z (A 0) (b • l) (b • m))) (code (board z (A 1) l' m')) (marks I) P₁.val := by
  have g (s : ℝ) (hs : s ∈ J) : Returns (2*k) (A s) :=
    good_returns t.hr t.hk tu base (bounds s hs).1 (bounds s hs).2.2
  exact Pair.to_colored early v.as_pair n ha un flat deg v.column v.continuous px (v.positive_null px g)
    col row left eqn cap strict el er base bounds small core hb ini fin h₁ h₂ h₃ h₄ e f

end
end Crossing
end Williams

namespace Williams
namespace Crossing
noncomputable section
open Action
open Matrix PowerSeries Rounding Filter
variable {I : Type} [Fintype I] [DecidableEq I]
variable {k d : ℕ} {r a : ℝ}
local notation "M" => Matrix I I S
local notation "G" => (Matrix I I S)ˣ
local notation "P" => Polynomial ℝ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
open scoped Topology
local notation "V" => I → ℝ
local notation "W" => I → S
local notation "RealM" => Matrix I I ℝ
variable {R h b : ℝ}
variable {A B T : Matrix I I S}
local notation "dim" => (Fintype.card I : ℝ)
variable {x x₀ x₁ : I → ℝ} {τ u s : ℝ}
variable {H K : Matrix I I S} {v : I → S}
variable {X : ℝ → I → ℝ} {Y U L : ℝ → Matrix I I S} {y : ℝ → I → S} {c : S}
variable {e u₁ : ℝ} {l : I → S}
variable {H₀ H₁ Z : Matrix I I S} {v₀ v₁ : I → S} {u₂ z : ℝ}
open Subdivision Rounding.Hub

theorem endpoints_to_colored {num : ℕ} (early : num < k)
    (n : 3 ≤ Fintype.card I)
    {c₀ : I → S}
    (p : EndpointData r R e u τ (2*k) c₀ H₀ x₀ v₀)
    (q : EndpointData r R e u τ (2*k) c₀ H₁ x₁ v₁)
    (data : RangeData h r R (τ*e) b (2*k) (start c₀) Z c (endpoint H₀ x₀ v₀).det)
    {t : Tuning r k (Fintype.card I) (accuracy r k (Fintype.card I))}
    (safety : Margins (Fintype.card I) τ e b u u₁ t.u t.z)
    {P₀ Q : G} (el : Elementary k P₀) (er : Elementary k Q)
    (flat : Vanish (2*k) (P₀.val - 1))
    (eqn : P₀.val * endpoint H₀ x₀ v₀ = endpoint H₁ x₁ v₁ * Q.val)
    (col : Spec r P₀.val *ᵥ x₀ = x₁)
    (sign : Oriented h r (endpoint H₁ x₁ v₁) P₀.val x₀ x₁)
    (cap : 24*(Numerical.scale r (Fintype.card I)^16*r^k) ≤ 1) (strict : r < 1)
    (base : Base r k t.rho c₀)
    (tu : 0 < t.u) (small : r^(2*(2*k)) ≤ t.margin)
    {l m l' m' : I → S} (core : Strong r (endpoint H₀ x₀ v₀) l m)
    {f : ℝ} (hf : 0 < f) {z : S}
    (ini : Valid (board z (endpoint H₀ x₀ v₀) (f • l) (f • m)))
    (fin : Valid (board z (endpoint H₁ x₁ v₁) l' m'))
    (h₁ : Slow k (f • l)) (h₂ : Slow k (f • m)) (h₃ : Slow k l') (h₄ : Slow k m')
    (a₀ : Same (P₀.val *ᵥ (f • l)) l') (b₀ : Same ((f • m) ᵥ* (Q⁻¹).val) m') :
    Anchored num id none (code (board z (endpoint H₀ x₀ v₀) (f • l) (f • m)))
      (code (board z (endpoint H₁ x₁ v₁) l' m')) (marks I) P₀.val := by
  have d := congrArg Matrix.det eqn
  rw [det_mul,det_mul,el.vertex.dt,er.vertex.dt,one_mul,mul_one] at d
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨Mₛ,Hₛ,Kₛ,Xₛ,yₛ,pole,px,cx,dx,left,right,w⟩ := one_pole_path j p q d data safety
  rw [← left] at core ini
  rw [← right] at fin
  rw [← left,← right] at eqn ⊢
  rw [← right,← cx,← dx] at sign
  obtain ⟨U,D,lift,un,jet,deg⟩ := obtain_poly el flat
  obtain ⟨α,ha,norm⟩ := pole.orientation el er eqn sign
  rw [lift,spec_cast] at norm col
  rw [← cx,← dx] at col
  exact OnePole.to_colored early pole n px un jet deg col ha norm lift eqn cap strict el er tu base w small
    core hf ini fin h₁ h₂ h₃ h₄ a₀ b₀

end
end Crossing
end Williams

namespace Williams
namespace Crossing
noncomputable section
open Action
open Matrix PowerSeries Rounding Filter
variable {I : Type} [Fintype I] [DecidableEq I]
variable {k d : ℕ} {r a : ℝ}
local notation "M" => Matrix I I S
local notation "G" => (Matrix I I S)ˣ
local notation "P" => Polynomial ℝ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
open scoped Topology
local notation "V" => I → ℝ
local notation "W" => I → S
local notation "RealM" => Matrix I I ℝ
variable {R h b : ℝ}
variable {A B T : Matrix I I S}
local notation "dim" => (Fintype.card I : ℝ)
open Subdivision Rounding.Hub
variable {z w f₀ f₁ : S} {f τ e u : ℝ} {D D₀ D₁ : Matrix I I S}
variable {l m l₀ m₀ l₁ m₁ l' m' : I → S}
local notation "HubM" => Matrix (Option I) (Option I) S
variable {a₀ b₀ : I → S} {P₀ Q : Matrix I I S}
variable {base : I → S}
variable {c : S} {Z : Matrix I I S} {u₁ : ℝ}

theorem prepared_to_colored {num : ℕ} (early : num < k)
    (n : 3 ≤ Fintype.card I) (g : HubPole r R f z w)
    (p : Prepared r R f e u τ (2*k) z w base D₀ l₀ m₀)
    (q : Prepared r R f e u τ (2*k) z w base D₁ l₁ m₁)
    (data : RangeData h r R (τ*e) b (2*k) (start base) Z c (schur w D₀ l₀ m₀).det)
    {t : Tuning r k (Fintype.card I) (accuracy r k (Fintype.card I))}
    (safety : Margins (Fintype.card I) τ e b u u₁ t.u t.z)
    {E F : G} (el : Elementary k E) (er : Elementary k F)
    (flat : Vanish (2*k) (E.val - 1))
    (pair : Lifted z D₀ D₁ l₀ m₀ l₁ m₁ E.val F.val a₀ b₀)
    (sign : Oriented h r (schur w D₁ l₁ m₁) E.val (leading f r l₀) (leading f r l₁))
    (cap : 24*(Numerical.scale r (Fintype.card I)^16*r^k) ≤ 1) (strict : r < 1)
    (pos : Base r k t.rho base) (tu : 0 < t.u) (small : r^(2*(2*k)) ≤ t.margin) :
    Anchored num id none (code (hub z D₀ l₀ m₀)) (code (hub z D₁ l₁ m₁)) (marks I) E.val := by
  have core := g.strong p.graph p.column.pos p.live
  have pc := pair.column g p.graph q.graph
  have b := endpoints_to_colored early (P₀ := E) (Q := F) (t := t) (h := h) (b := b) (u₁ := u₁)
    (z := z) (l := normalBoundary f w l₀) (m := normalBoundary f w m₀)
    (l' := w • l₁) (m' := w • m₁) (f := f) (Z := Z) (c := c)
    n (p.as_data g) (q.as_data g)
  simp only [regularHub,regular_eq,boundary_scale g.pos,hub_board g.inv] at b
  exact b data safety el er flat (pair.intertwines g.inv) pc sign cap strict pos tu small core
    g.pos p.graph q.graph (slow_weaken p.enter _) (slow_weaken p.leave _)
    (slow_weaken q.enter _) (slow_weaken q.leave _) (pair.same_left g.inv)
    (pair.same_right g.inv F.val_inv er.inv.poly)

end
end Crossing
end Williams

namespace Williams
namespace Crossing
noncomputable section
open Action
open Matrix PowerSeries Rounding Filter
variable {I : Type} [Fintype I] [DecidableEq I]
variable {k d : ℕ} {r a : ℝ}
local notation "M" => Matrix I I S
local notation "G" => (Matrix I I S)ˣ
local notation "P" => Polynomial ℝ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
open scoped Topology
local notation "V" => I → ℝ
local notation "W" => I → S
local notation "RealM" => Matrix I I ℝ
variable {R h b : ℝ}
variable {A B T : Matrix I I S}
local notation "dim" => (Fintype.card I : ℝ)
open Subdivision Rounding.Hub
variable {z w f₀ f₁ : S} {f τ e u : ℝ} {D D₀ D₁ : Matrix I I S}
variable {l m l₀ m₀ l₁ m₁ l' m' : I → S}
local notation "HubM" => Matrix (Option I) (Option I) S
variable {θ : ℝ} {n : ℕ}
variable {base : I → S} {Z : Matrix I I S} {δ c : S}

theorem calibrated_to_colored {num : ℕ} (early : num < k)
    (n : 3 ≤ Fintype.card I) (t : Window r b θ k (Fintype.card I))
    (hh : 0 < h) (order : h < r) (ext : r < R)
    (g : HubPole r R f z w) (d : Dominant h R (hub z D₀ l₀ m₀).det c)
    (low : Base R k (rho b) base)
    (p : Prepared r R f (topError b θ) (lowMargin b θ) b (2*k) z w base D₀ l₀ m₀)
    (q : Prepared r R f (topError b θ) (lowMargin b θ) b (2*k) z w base D₁ l₁ m₁)
    {E F : G} (el : Elementary k E) (er : Elementary k F)
    (flat : Vanish (2*k) (E.val - 1))
    {x y : I → S} (pair : Lifted z D₀ D₁ l₀ m₀ l₁ m₁ E.val F.val x y)
    (sign : Oriented h r (schur w D₁ l₁ m₁) E.val (leading f r l₀) (leading f r l₁)) :
    Anchored num id none (code (hub z D₀ l₀ m₀)) (code (hub z D₁ l₁ m₁)) (marks I) E.val := by
  obtain ⟨γ,hγ⟩ := inner_data hh order ext g p.graph d
  obtain ⟨Z,z'⟩ := ready_range t low hγ
  obtain ⟨u,safety,rho_eq,tu,small⟩ := t.calibrated
  have hbase : Base r k u.rho base := by rw [rho_eq]; exact base_lower g.hr.le g.hrR low
  exact prepared_to_colored early n g p q z' safety el er flat pair sign t.cap t.strict hbase tu small

end
end Crossing
end Williams
