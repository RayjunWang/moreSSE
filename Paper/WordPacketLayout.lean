import Paper.WordPacket

/-!
# The factor packet and the natural matrix ports carry the same wires
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

def packetBits (p : ℕ → Params) :=
  arr (fun n => Fin ((p n).h+1)) (arr (fun _ => Bool) (matrixBits p))

theorem packet_layout (p : ℕ → Params) (n : ℕ) :
    Layout (packetBits p n) (bits (p n)) := by
  let m := ((field_layout (p n).b).vector (Equiv.refl (Fin (p n).d))).vector
    (Equiv.refl (Fin (p n).d))
  exact ((m.vector finTwoEquiv.symm).vector (Equiv.refl (Fin ((p n).h+1)))).cast
    (by rw [Params.h_succ, Params.n]; ring)

theorem read_table (I : Type) {X Y : Type} (f : X → Y) (T : Code Y) :
    read (fun a : I → X => fun i => f (a i)) (tab I T) = tab I (read f T) := by
  ext w
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.mp hg
    exact Set.mem_iUnion.mpr ⟨i, _, ⟨v, hv, rfl⟩, rfl⟩
  · intro h
    obtain ⟨i, _, ⟨v, hv, rfl⟩, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨_, Set.mem_iUnion.mpr ⟨i, v, hv, rfl⟩, rfl⟩

theorem read_packet (p : ℕ → Params) (n : ℕ) :
    read (forget (p n)) (wordBits p n) = packetBits p n := by
  let m := (p n).d
  let t := Fin ((p n).h+1)
  let w := num (fun j => (p j).b) n
  let v : Fin (2^(p n).b) → ℕ := Fin.val
  let row := fun x : Fin m → Fin (2^(p n).b) => fun j => v (x j)
  let mat := fun x : BMat (p n) => fun i => row (x i)
  let two := fun x : Bool → BMat (p n) => fun s => mat (x s)
  change read (fun x : Packet (p n) => fun a => two (x a))
    (tab t (tab Bool (tab (Fin m) (tab (Fin m) w)))) = _
  rw [read_table t two, read_table Bool mat, read_table (Fin m) row, read_table (Fin m) v]
  rfl

theorem packet_iff {X : ℕ → Type} {S : Ports X} {p : ℕ → Params}
    {f : ∀ n, X n → Packet (p n)} :
    Gets S (packetBits p) f ↔ Gets S (wordBits p) (fun n x => forget (p n) (f n x)) := by
  have eq : packetBits p = via (wordBits p) (fun n => forget (p n)) :=
    funext fun n => (read_packet p n).symm
  rw [eq]
  exact Gets.via_iff

end SSEID.Circuit.Encoding
end
