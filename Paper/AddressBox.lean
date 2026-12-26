import Paper.AddressSigned
import Paper.FormsGraph

/-! # Indexing the entire graph by counters, with no vertex list -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}
open Matrix Forms
variable {X Y : Tuple (Option (Fin s)) n} {A B : Forms.Square n}

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Index (s n : ℕ) := Pair n × Option (Fin s)

def pair (n : ℕ) : Pair n ≃ Fin (n*n) := finProdFinEquiv

def index (s n : ℕ) : Index s n ≃ Fin (n*n*(s+1)) :=
  ((pair n).prodCongr (finSuccEquiv s).symm).trans finProdFinEquiv

abbrev Label (n N : ℕ) := Box (n*n) N
abbrev Node (s n N : ℕ) := Box (n*n*(s+1)) N

def code (N : ℕ) (A : Forms.Square n) : Label n N :=
  save N (pair n) fun i => A i.1 i.2

def matrix (a : Label n N) : Forms.Square n :=
  Matrix.of fun i j => cell (pair n) a (i,j)

def addr (N : ℕ) (X : Tuple (Option (Fin s)) n) : Node s n N :=
  save N (index s n) fun i => X i.2 i.1.1 i.1.2

def tuple (b : Node s n N) : Tuple (Option (Fin s)) n :=
  fun i => Matrix.of fun j k => cell (index s n) b ((j,k),i)

theorem small (a : Label n N) : Within N (matrix a) :=
  fun _ _ => cell_bound ..

theorem vertex (b : Node s n N) : Vertex N (tuple b) :=
  fun _ _ _ => cell_bound ..

theorem matrix_code (w : Within N A) : matrix (code N A) = A :=
  Matrix.ext fun i j => cell_read (pair n) (fun p => A p.1 p.2) (fun p => w p.1 p.2) (i,j)

theorem tuple_addr (w : Vertex N X) : tuple (addr N X) = X :=
  funext fun i => Matrix.ext fun j k => cell_read (index s n)
    (fun p => X p.2 p.1.1 p.1.2) (fun p => w p.2 p.1.1 p.1.2) ((j,k),i)

def vertices (s n N : ℕ) := base N ^ (n*n*(s+1))
def labels (n N : ℕ) := base N ^ (n*n)

theorem count_vertices (s n N : ℕ) : vertices s n N = (tuples s n N).length :=
  (tuples_size ..).symm

theorem count_labels (n N : ℕ) : labels n N = (squares n N).length :=
  (squares_size ..).symm

end WilliamsSSE.Paper.Address
