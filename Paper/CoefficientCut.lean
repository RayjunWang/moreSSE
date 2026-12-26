import Paper.CoefficientSurjection

/-! # Imposing the relation q t^i = 0 before reducing the constants -/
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
variable {i k : ℕ} {x : RingAt N}

def relator (N q i : ℕ) := (q:RingAt N)*tau N^i

def Cut (N q i : ℕ) := RingAt N ⧸ Ideal.span {relator N q i}

instance (N q i : ℕ) : CommRing (Cut N q i) :=
  inferInstanceAs (CommRing (RingAt N ⧸ Ideal.span {relator N q i}))

def out (N q i : ℕ) : RingAt N →+* Cut N q i := killIdeal (relator N q i)

theorem out_onto (N q i : ℕ) : Function.Surjective (out N q i) :=
  Ideal.Quotient.mk_surjective (I:=Ideal.span {relator N q i})

theorem out_ker (x : RingAt N) : out N q i x=0 ↔ relator N q i ∣ x := kills ..

theorem rel_succ (N q i : ℕ) : relator N q (i+1)=relator N q i * tau N := by
  rw [relator,relator,pow_succ,mul_assoc]

def down (N q i : ℕ) : Cut N q (i+1) →+* Cut N q i :=
  Ideal.Quotient.lift (Ideal.span {relator N q (i+1)}) (out N q i) (by
    intro x e
    rw [out_ker]
    exact dvd_trans ⟨_,rel_succ N q i⟩ (Ideal.mem_span_singleton.mp e))

theorem down_out (x : RingAt N) : down N q i (out N q (i+1) x)=out N q i x := rfl

theorem down_onto (N q i : ℕ) : Function.Surjective (down N q i) := by
  intro x
  obtain ⟨a,rfl⟩ := out_onto _ _ _ x
  exact ⟨out N q (i+1) a,rfl⟩

def eta (N q i : ℕ) := out N q (i+1) (relator N q i)

def varT (N q i : ℕ) := out N q (i+1) (tau N)

theorem down_ker (N q i : ℕ) (x : Cut N q (i+1)) (e : down N q i x=0) :
    eta N q i ∣ x := by
  obtain ⟨a,rfl⟩ := out_onto _ _ _ x
  exact map_dvd (out _ _ _) ((out_ker _).mp e)

theorem cut_kill (N q i : ℕ) : eta N q i * varT N q i = 0 := by
  rw [eta,varT,← map_mul,← rel_succ,out_ker]

theorem cut_first (x : Cut N q (i+1)) :
    ∃ (m : ℤ) (y : Cut N q (i+1)), x=m+varT N q i*y := by
  obtain ⟨a,rfl⟩ := out_onto _ _ _ x
  obtain ⟨m,b,rfl⟩ := first_term N a
  exact ⟨m,out _ _ _ b,by rw [map_add,map_intCast,map_mul];rfl⟩

end WilliamsSSE.Paper.Coefficients
end
