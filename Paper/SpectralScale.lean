import Paper.SpectralBalance

/-! # Functoriality of the relative word for two presentation pairs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M T : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  {k c p n m N l : ℕ} {P Q L D : Matrix I I Z} {e : I ↪ ℕ}
  {a b : I → M} {u v : I → T}

def supplied (q : Bridge.Pair P P a b) {z : St (RingAt k)}
    (r : Preserves e z ((reduce k).mapMatrix P))
    {x y : St Z} (l : Displays e x q.L) (d : Displays e y q.D) :
    Bridge.Lifts e k P P a b where
  toPair := q
  u := x
  v := y
  left_lift := l
  right_lift := d
  W := z
  src := r
  dst := r

theorem scale_word (e : I ↪ ℕ) (hk : 0 < k) (c : ℕ)
    (p : Bridge.Pair P P a b) (q : Bridge.Pair Q Q u v)
    (t : P.det.coeff 0=1) (f : (substY c).mapMatrix P=Q)
    (l : (substY c).mapMatrix p.L=q.L) (d : (substY c).mapMatrix p.D=q.D) :
    ∃ (s : Bridge.Lifts e k P P a b) (r : Bridge.Lifts e k Q Q u v),
      r.relative hk=push (scale c k) (s.relative hk) := by
  obtain ⟨z,i,j⟩ := compatible e c k t
  rw [f] at j
  obtain ⟨x,h⟩ := p.left e
  obtain ⟨y,g⟩ := p.right e
  have h' := display_map (substY c) h (l.symm ▸ q.left)
  have g' := display_map (substY c) g (d.symm ▸ q.right)
  rw [l] at h'
  rw [d] at g'
  refine ⟨supplied p i h g,supplied q j h' g',?_⟩
  rw [Lifts.relative,Lifts.relative,strip_map _ _ _ (aug_scale c hk)]
  congr 1
  change Character.comparison (reduce k) (push (scale c k) z) (push (scale c k) z)
    (push (substY c) x) (push (substY c) y) =
      push (scale c k) (Character.comparison (reduce k) z z x y)
  simp only [Character.comparison,commutes,map_mul,map_inv]

end WilliamsSSE.Paper.Spectral
end
