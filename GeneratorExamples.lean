import Paper.GeneratorCertificate

/-! # Executable regression checks for row completion

These eight checks exercise the compiled algorithm. The universal theorems in
`Paper.GeneratorCertificate` do not depend on evaluation of these examples. -/
set_option autoImplicit false
open WilliamsSSE.Paper.Generators
namespace GeneratedExamples
def tuple {n : ℕ} (v : Fin n → ℕ) := List.ofFn v
def answers {n : ℕ} (L : List (Fin n → ℤ)) := (generate L).image tuple

#guard answers (n:=0) [] == ∅
#guard answers (n:=2) [] == {[1,0],[0,1]}
#guard answers [![2,-3]] == {[3,2]}
#guard answers [![1,1,-2]] == {[0,2,1],[1,1,1],[2,0,1]}
#guard answers [![1,1,-2],![1,-1,0]] == {[1,1,1]}
#guard answers [![1,-1,0],![1,1,-2],![1,-1,0]] == {[1,1,1]}
#guard answers [![0,0,0]] == {[1,0,0],[0,1,0],[0,0,1]}
#guard answers [![1,1,2,3]] == ∅

end GeneratedExamples
