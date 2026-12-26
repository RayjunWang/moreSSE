import Paper.CoefficientPairing

/-! # Commuting a root through a word trivial in a complementary quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}

def Compatible (f : R →+* S) (g : St R →* G) (a : R) :=
  ∀ (i j k l : ℕ), i ≠ j → k ≠ l → ∀ b, f b=0 →
    Commute (g (root i j a)) (g (root k l b))

theorem row_comm {L : List ℕ} {v : Vec R}
    (a0 : Compatible f g a) (ip : i ≠ p) (np : p ∉ L)
    (e : ∀ k ∈ L, f (v k)=0) :
    Commute (g (root i p a)) (g ((family R).dual.col p v L)) := by
  induction L with
  | nil => rw [Roots.col,map_one];exact Commute.one_right _
  | cons k L ih =>
    simp only [List.mem_cons,not_or] at np
    rw [Roots.col,map_mul]
    exact (a0 _ _ _ _ ip np.1 (-(v k)) (by rw [map_neg,e k (by simp),neg_zero])).mul_right
      (ih np.2 (by intro j hj; exact e _ (by simp [hj])))

theorem mixed (h : push f z=1) (ann : ∀ x, f x=0 → a*x=0)
    (a0 : Compatible f g a) (ij : i ≠ j) : Commute (g z) (g (root i j a)) := by
  let X := family R
  have hz : X.Rep z (fun v => project z v) := rep_iff.mpr (fun _ => rfl)
  obtain ⟨B,hb⟩ := hz.pairing
  let L := (i :: j :: B).dedup
  have hn : L.Nodup := List.nodup_dedup _
  have im : i ∈ L := by simp [L]
  have jm : j ∈ L := by simp [L]
  obtain ⟨hc,D,hu,hd⟩ := hb L (fun _ hv => by simp [L,hv]) hn
  obtain ⟨p,hp⟩ := Finset.exists_notMem L.toFinset
  have np : p ∉ L := by simpa using hp
  have ip : i ≠ p := fun e => np (e ▸ im)
  have pj : p ≠ j := fun e => np (e ▸ jm)
  have c : Commute z (root i p a) := by
    have u := hc p np (single i a)
    dsimp only at u
    rw [fixed_column h ann,X.col_single hn im np] at u
    exact u
  let v := D (single j (-1)) - single j (-1)
  have e : ∀ k ∈ L, f (v k)=0 := by
    intro k km
    rw [show v k = _ from Pi.sub_apply _ _ k,map_sub]
    exact sub_eq_zero.mpr (row_mod hn jm hd h _ k km rfl)
  have r : z * root p j 1 = root p j 1 * X.dual.col p v L * z := by
    have u := hu p np (single j (-1))
    have w : X.dual.col p (D (single j (-1))) L =
        X.dual.col p (single j (-1)) L * X.dual.col p v L := by
      rw [X.dual.col_add np]
      exact X.dual.col_congr p (fun k _ => by simp [v])
    rw [w,X.dual.col_single hn jm np] at u
    change z * root p j (- -1 : R) = root p j (- -1 : R) * _ * z at u
    rw [neg_neg] at u
    exact u
  have t := comm_bracket (c.map g) (by simpa only [map_mul] using congrArg g r)
    (row_comm a0 ip np e).symm
  rw [bracket,← map_mul,← map_mul,← map_inv,← map_mul,rchain ip pj ij,
    mul_one,mul_inv_cancel_right] at t
  exact t

end WilliamsSSE.Paper.Coefficients
end
