import Paper.BlockSecurity
import Paper.ColumnLayout

/-! # Exact tape lengths for the generator -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}

variable (f : Vec n → Vec n)

def rowLen (n : ℕ) := trials (n+3) * n
def auxLen := (n+2)*rowLen n +
  ((initialWidth f + rowLen n - 1) + ∑ i, (laterWidth f i + trials (n+3) - 1))
def seedLen := rowLen n + auxLen f
def publicLen := auxLen f + payload f
def rowsCode (n : ℕ) := tab (Ix n) (coord n)
def masksCode (n : ℕ) := tab (Stage n) (rowsCode n)
def auxCode : Code (Aux f) := duo (masksCode n)
  (duo (coord (initialWidth f + rowLen n - 1)) (gridCode fun i => laterWidth f i + trials (n+3)-1))
def seedCode := duo (rowsCode n) (auxCode f)
def dataCode : Code (Data f) := duo (coord (initialWidth f)) (gridCode (laterWidth f))
def publicCode := duo (auxCode f) (dataCode f)
def stack (n : ℕ) : Rows n ≃ Vec (rowLen n) := Codec.fields _ (Equiv.refl _)
def mats (n : ℕ) : Masks n ≃ Vec ((n+2)*rowLen n) := Codec.fields _ (stack n)
def auxLayout : Aux f ≃ Vec (auxLen f) :=
  Codec.join (mats n) (Codec.join (Equiv.refl _)
    (concatenate fun i => laterWidth f i + trials (n+3)-1))

def singleLayout : Seed f ≃ Vec (seedLen f) := Codec.join (stack n) (auxLayout f)
def dataLayout : Data f ≃ Vec (payload f) := Codec.join (Equiv.refl _) (concatenate _)
def publicLayout : Public f ≃ Vec (publicLen f) := Codec.join (auxLayout f) (dataLayout f)

theorem row_layout (n : ℕ) : Layout (rowsCode n) (stack n) :=
  Layout.vector (Equiv.refl _) (Layout.refl n)
theorem masks_layout (n : ℕ) : Layout (masksCode n) (mats n) :=
  Layout.vector (Equiv.refl _) (row_layout n)
theorem aux_layout : Layout (auxCode f) (auxLayout f) :=
  (masks_layout n).prod ((Layout.refl _).prod (ragged_layout _))
theorem source_layout : Layout (seedCode f) (singleLayout f) :=
  (row_layout n).prod (aux_layout f)
theorem data_layout : Layout (dataCode f) (dataLayout f) :=
  (Layout.refl _).prod (ragged_layout _)
theorem public_layout : Layout (publicCode f) (publicLayout f) :=
  (aux_layout f).prod (data_layout f)

theorem stretch : seedLen f + 1 ≤ publicLen f := by
  unfold seedLen publicLen rowLen
  have := payload_lower f
  omega

def budgetLen (n : ℕ) := 4096*(n+3)^7

theorem sized : publicLen f ≤ budgetLen n := by
  let r := n+3
  let T := trials r
  have h₀ : initialWidth f ≤ T * n := initial_upper f
  have h₁ : ∑ i, laterWidth f i ≤ (n+2)*T := by
    have z := sum_le_sum (s:=univ) (fun i _ => later_upper f i)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using z
  have h₂ : ∑ i, (laterWidth f i + T - 1) ≤ (n+2)*(T+T) := by
    have z := sum_le_sum (s:=univ) (fun i _ => (Nat.sub_le (laterWidth f i+T) 1).trans
      (Nat.add_le_add (later_upper f i) (le_refl T)))
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using z
  have u : publicLen f ≤ (n+2)*(T*n) + ((T*n+T*n) + (n+2)*(T+T)) + (T*n+(n+2)*T) := by
    unfold publicLen auxLen payload rowLen
    unfold T r at *
    omega
  apply u.trans
  unfold T r trials budgetLen
  ring_nf
  omega

end SSEID.Hill
end
