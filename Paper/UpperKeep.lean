import Paper.UpperRemove

/-! # The two diagonal blocks normalize the upper rectangle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}

def Keeps (v : St R) := ∀ ⦃x : St R⦄, Cross x → ∃ y, Cross y ∧ v*x=y*v

theorem Keeps.mul (h : Keeps u) (b : Keeps v) : Keeps (u*v) := by
  intro x t
  obtain ⟨y,q,e⟩ := b t
  obtain ⟨w,c,d⟩ := h q
  exact ⟨w,c,by rw [mul_assoc,e,← mul_assoc,d,mul_assoc]⟩

theorem Keeps.one : Keeps (1:St R) := fun x t => ⟨x,t,by rw [mul_one,one_mul]⟩

theorem Keeps.of_root (b : ∀ (i j : ℕ) (a : R), ∃ y, Cross y ∧
    v * root (even i) (odd j) a = y*v) : Keeps v := by
  intro x t
  induction t with
  | one => exact ⟨1,.one,by rw [mul_one,one_mul]⟩
  | @elem i j _ a => exact b i j a
  | mul _ _ h q =>
    obtain ⟨r,e,f⟩ := h
    obtain ⟨s,d,g⟩ := q
    exact ⟨_,e.mul d,by rw [← mul_assoc,f,mul_assoc,g,← mul_assoc]⟩

theorem cross (i j : ℕ) (a : R) : Cross (root (even i) (odd j) a) :=
  .elem (Set.mem_univ _) a

theorem evenKeeps (h : i ≠ j) (a : R) : Keeps (root (even i) (even j) a) := by
  apply Keeps.of_root
  intro p q b
  by_cases t : j=p
  · subst p
    refine ⟨_,(cross i q (a*b)).mul (cross j q b),?_⟩
    rw [mul_assoc]
    exact (family R).chain (even.injective.ne h) (separate _ _) (separate _ _) a b
  exact ⟨_,cross p q b,((family R).apart (even.injective.ne h) (separate _ _)
    (separate i q) (even.injective.ne t) a b).eq⟩

theorem oddKeeps (h : i ≠ j) (a : R) : Keeps (root (odd i) (odd j) a) := by
  apply Keeps.of_root
  intro p q b
  by_cases t : i=q
  · subst q
    refine ⟨_,(cross p j (-(b*a))).mul (cross p i b),?_⟩
    rw [mul_assoc]
    exact (family R).chain_rev (separate _ _) (odd.injective.ne h) (separate _ _) b a
  exact ⟨_,cross p q b,((family R).apart (odd.injective.ne h) (separate _ _)
    (odd.injective.ne t) (separate p j).symm a b).eq⟩

theorem movedKeeps (f : ℕ ↪ ℕ)
    (b : ∀ ⦃i j⦄, i ≠ j → ∀ a : R, Keeps (root (f i) (f j) a)) (z : St R) :
    Keeps (move f z) := by
  obtain ⟨_,h⟩ := word z
  induction h with
  | one => rw [map_one]; exact Keeps.one
  | @root i j ij a =>
    change Keeps (move f (root i j a))
    rw [move_root]
    exact b ij a
  | mul _ _ x y => rw [map_mul]; exact x.mul y

theorem packedKeeps (x y : St R) : Keeps (pack x y) :=
  (movedKeeps odd (fun _ _ => oddKeeps) y).mul (movedKeeps even (fun _ _ => evenKeeps) x)

end WilliamsSSE.Paper.Upper
end
