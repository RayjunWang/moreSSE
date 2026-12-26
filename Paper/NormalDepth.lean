import Paper.ProtectedSparse

/-! # Keep track of all quantitative choices in the normalization -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {s : Scale} {ν ρ R₀ h r R u a b L μ f : ℝ} {w z : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {t : Pin I} {q : Pin J}

variable {ι C A M : ℕ}

variable {l₀ l₁ : ℕ}


theorem preserving
    (v : Matched t q h ν R₀ u b j)
    (co : Counts t h ν ρ l₀) (co' : Counts q h ν ρ l₁)
    (t₀ : l₀ ≤ n) (t₁ : l₁ ≤ n)
    (y : Depth (Duration.initial t l) (Fintype.card I + Fintype.card J) m N j d ι T k n M B D L)
    (e : Space h u R₀ ρ b ι B)
    (z : Center h R₀ u b r (Perron.loops t (n+1)) w)
    (a : 1-h/r ≤ 1/L^2)
    (b₀ : L^5000*(ν*R₀)^n ≤ 1) (g : L^54 ≤ ν^n)
    (x : u^d ≤ (ν*h)^10) (j₀ : ρ*(ν*R₀)^ι ≤ 1/4) :
    ∃ p : Parameters t q m N l j h ν R₀ ρ,
      p.T = T ∧ p.n = n ∧ p.s.L = L ∧ p.r = r ∧ p.R = wider L r := by
  have hp := v.source.start
  have ν₀ := v.source.growth
  have vp := zero_lt_one.trans ν₀
  have rp := hp.trans z.moved
  obtain ⟨s,hs,eq,cap⟩ := scales hp ν₀ z.moved z.upper v.limit
    (y.min.trans y.large) (e.ratio.trans y.large) b₀
  subst L
  let R := wider s.L r
  have rr : r < R := wider_lt rp s.positive
  have k₀ := y.twice
  have n₀ := y.length
  have bl := y.large
  have ell : (↑(2^T:ℕ) : ℝ) ≤ s.L := (Nat.cast_le.mpr y.card).trans bl
  have rad : Radii s r R (2^T) :=
    radii hp z.moved (e.inverse.trans bl) (cap.trans_lt (outer_lt v)) a ell
  have h₀ := power_room ν₀ hp (z.moved.trans rr).le rp z.upper
    (v.limit.trans (outer_lt v)) y.deep x eq
  have h₁ : R^(2^T) ≤ s.val 2 (-300) := by
    rw [k₀] at rad ⊢
    exact reserve rad h₀
  have re : Renewal s r R (Real.sqrt (residue r w)) (lift (central t n) () ()) w j := by
    rw [central_read]
    exact renewal v z (e.loops.trans bl) rr.le cap
  have tr := traffic hp z.moved ν₀ co.pos (show R = _ from rfl) cap v.source.room
    (le_trans (by linarith [co.pos]) (e.cost.trans bl)) y.horizon a eq
    (show n+n ≤ 2^T by omega) ι (e.time.trans bl) y.repeats j₀
  obtain ⟨p,c,alloc⟩ := allocate s.large g
  have f : 16 ≤ s.L*r := by
    have q := (div_le_iff₀ hp).mp (e.price.trans bl)
    exact q.trans (mul_le_mul_of_nonneg_left z.moved.le s.positive.le)
  have l₂ : R^n ≤ 2*r^n := by
    apply le_trans (drift_all hp z.moved s.large a n ((Nat.cast_le.mpr (by omega : n ≤ 2^T)).trans ell))
    gcongr
    exact z.moved.le
  refine ⟨⟨n,T,B,M,p,c,k,D,s,r,R,Real.sqrt (residue r w),w,k₀,y.above,y.space,y.four,
    y.bound,y.sum,y.grow,alloc.share s.large bl,
    alloc.edges co t₀ (y.cost e.cost) (e.cost.trans bl),
    alloc.edges co' t₁ (y.cost e.cost) (e.cost.trans bl),tr,y.height,n₀,
    z.moved,cap,rad,re,h₁,fun {_} => alloc.prices vp rp f l₂ eq,?_⟩, rfl,rfl,rfl,rfl,rfl⟩
  have d₀ := y.above
  exact windows rp z.upper (v.limit.trans (outer_lt v)) e.near y.min y.size
    (by omega) (le_trans (by omega) y.card) h₀

/-- The normalization works at every sufficiently large dyadic cutoff. -/
theorem all_depths (v : Matched t q h ν R₀ u b j) (a₀ : Ample l t)
    (co : Counts t h ν ρ l₀) (co' : Counts q h ν ρ l₁) (m N : ℕ) :
    ∀ᶠ T in atTop, ∃ p : Parameters t q m N l j h ν R₀ ρ,
      p.T = T ∧ p.n = Timing.length T ∧ p.s.L = budget T ∧ p.R = wider p.s.L p.r := by
  have hp := v.source.start
  have h₀ := hp.trans v.widen
  have h₁ := h₀.trans v.limit
  have g := v.source.growth
  have vp := zero_lt_one.trans g
  obtain ⟨d,f⟩ := small_rate h₀.le (v.limit.trans (outer_lt v)) (show 0 < (ν*h)^10 by positivity)
  obtain ⟨ι,i⟩ := decays (mul_pos vp h₁).le v.source.room ρ
  filter_upwards [(depths (Duration.initial t l) (Fintype.card I + Fintype.card J) m N j d ι).and
      ((space h u R₀ ρ b ι).and ((center_time v a₀).and
      ((cooling (mul_pos vp h₁).le v.source.room 5000).and ((heating g 54).and
      ((grows_length.eventually (eventually_ge_atTop l₀)).and
       (grows_length.eventually (eventually_ge_atTop l₁)))))))] with T H
  obtain ⟨⟨k,y⟩,e,⟨r,w,z,s⟩,a,b,t₀,t₁⟩ := H
  obtain ⟨p,pt,pn,pl,pr,pR⟩ := preserving v co co' t₀ t₁ y e z s a b f i

  exact ⟨p,pt,pn,pl,by rw [pR,pl,pr]⟩

end WilliamsSSE.Paper.Normalization
end
