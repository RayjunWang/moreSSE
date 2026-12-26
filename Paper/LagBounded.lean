import Paper.LagTravel

/-! # A uniform exponential lag with the optional realization condition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.PositiveDelay Williams.Components
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [LinearOrder I] [LinearOrder J] [LinearOrder K]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {U : Matrix I J ℕ} {V : Matrix J I ℕ} {X : Matrix J K ℕ} {Y : Matrix K J ℕ}
  {k q m n b t : ℕ} {p : Prop}

def bits (n b : ℕ) := n+(liveBits n (trimBits n b)+n+1)+1

theorem shorten (i : Fintype.card I ≤ n) (j : Fintype.card J ≤ n)
    (v : ∀ i j, A i j≤2^b) (w : ∀ i j, B i j≤2^b) (h : Lag A B U V k) :
    ∃ d X Y, 0<d ∧ d≤2^bits n b ∧ Lag A B X Y d ∧
      (Realizes A B U → Realizes A B X) := by
  obtain ⟨a⟩ := trim A i
  obtain ⟨r⟩ := trim B j
  have l := entries i a.bound v a.pair a.live
  have m := entries j r.bound w r.pair r.live
  obtain ⟨t,f⟩ := outward a r h
  obtain ⟨d,X,Y,p,u,z,g⟩ := recurrent a.live r.live a.size r.size l m t
  obtain ⟨o,c⟩ := home a r z
  have α : Forms.Fits a.time n := a.bound.trans (Forms.count _)
  have β : Forms.Fits r.time n := r.bound.trans (Forms.count _)
  exact ⟨r.time+(d+a.time),_,_,by omega,β.add (u.add α),o,fun x => c (g (f x))⟩

end WilliamsSSE.Paper.ShortLag
end
