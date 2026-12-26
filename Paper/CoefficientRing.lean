import Paper.CoefficientCyclic

/-! # The coefficient quotient and its truncation maps -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}

theorem pushed (f : R →+* S) (g : S →+* T) (z : St R) :
    push g (push f z) = push (g.comp f) z := by
  rw [← push_comp,MonoidHom.comp_apply]

def ModRing (N q : ℕ) := RingAt N ⧸ Ideal.span {(q:RingAt N)}

instance (N q : ℕ) : CommRing (ModRing N q) :=
  inferInstanceAs (CommRing (RingAt N ⧸ Ideal.span {(q:RingAt N)}))

def modOut (N q : ℕ) : RingAt N →+* ModRing N q := killIdeal (q:RingAt N)

theorem onto_mod (N q : ℕ) : Function.Surjective (modOut N q) := Ideal.Quotient.mk_surjective (I:=Ideal.span {(q:RingAt N)})

theorem mod_ker (x : RingAt N) : modOut N q x = 0 ↔ (q:RingAt N) ∣ x := kills .. 

theorem mod_eq {x y : RingAt N} : modOut N q x = modOut N q y ↔ (q:RingAt N) ∣ x-y := by
  rw [← mod_ker,map_sub,sub_eq_zero]

def lower (q : ℕ) (e : M ≤ N) : ModRing N q →+* ModRing M q :=
  Ideal.Quotient.lift (Ideal.span {(q:RingAt N)}) ((modOut M q).comp (downgrade e)) (by
    intro x g
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp g
    rw [RingHom.comp_apply,mod_ker,map_mul,map_natCast]
    exact dvd_mul_right _ _)

theorem lower_mod (e : M ≤ N) (x : RingAt N) :
    lower q e (modOut N q x) = modOut M q (downgrade e x) := rfl

theorem onto_lower (q : ℕ) (e : M ≤ N) : Function.Surjective (lower q e) := by
  intro x
  obtain ⟨a,rfl⟩ := onto_mod M q x
  obtain ⟨u,rfl⟩ := reduction_onto e a
  exact ⟨modOut N q u,lower_mod e u⟩

theorem lower_ker (q n : ℕ) (x : ModRing (n+1) q)
    (e : lower q (Nat.le_succ n) x=0) : modOut (n+1) q (tau (n+1)^n) ∣ x := by
  obtain ⟨a,rfl⟩ := onto_mod _ _ x
  rw [lower_mod,mod_ker] at e
  obtain ⟨b,v⟩ := e
  obtain ⟨c,rfl⟩ := reduction_onto (Nat.le_succ n) b
  obtain ⟨d,g⟩ := reduction_ker n (a-q*c) (by rw [map_sub,map_mul,map_natCast,v,sub_self])
  have t := congrArg (modOut (n+1) q) g
  rw [map_sub,(mod_ker _).mpr (dvd_mul_right _ _),sub_zero,map_mul,mul_comm] at t
  exact ⟨_,t⟩

end WilliamsSSE.Paper.Coefficients
end
