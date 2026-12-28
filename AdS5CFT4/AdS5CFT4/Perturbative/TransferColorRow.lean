import AdS5CFT4.Perturbative.TransferRTT
import AdS5CFT4.Perturbative.CyclicBonds

/-! # Closing the auxiliary transfer row on literal cyclic color traces

Summing the physical output spins first gives a two-spin auxiliary vertex with
actual matrix-valued letters. At zero spectral parameter a closed nonempty row
returns the original cyclic trace, hence has physical total momentum zero. A
single first derivative can be replaced, algebraically, by an adjacent exchange.
-/
namespace AdS5CFT4.Perturbative.XXX
open Matrix
open scoped BigOperators Kronecker
set_option linter.unusedSimpArgs false
variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

def rowWord : (n : ℕ) → Row n → Word
  | 0,_ => []
  | n+1,x => x.1::rowWord n x.2

@[simp] theorem length_rowWord (n : ℕ) (x : Row n) : (rowWord n x).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [rowWord,ih]

def chain {A : Type*} [Monoid A] (M : Bool→A) : Word → A
  | [] => 1
  | p::s => M p * chain M s

@[simp] theorem chain_append {A : Type*} [Monoid A] (M : Bool→A) (u v : Word) :
    chain M (u++v) = chain M u * chain M v := by
  induction u with
  | nil=>simp [chain]
  | cons p u ih=>simp [chain,ih,mul_assoc]

abbrev Strip (ι K : Type*) := Matrix (Bool×ι) (Bool×ι) K

def colorV (M : Bool→Mat ι K) (u : K) (p : Bool) : Strip ι K :=
  ∑ q : Bool,(vertex u p q) ⊗ₖ (M q)

/-- Exact sum over all outgoing spin words, before the auxiliary and color traces. -/
theorem row_contraction (M : Bool→Mat ι K) (u : K) (n : ℕ) (x : Row n) :
    chain (colorV M u) (rowWord n x) =
    ∑ y : Row n,(monoAt u n x y) ⊗ₖ (chain M (rowWord n y)) := by
  induction n with
  | zero =>
    change (1:Strip ι K)=∑ _ : Unit,(1:Aux K) ⊗ₖ (1:Mat ι K)
    simp [Matrix.one_kronecker_one]
  | succ n ih =>
    change colorV M u x.1 * chain (colorV M u) (rowWord n x.2)=
      ∑ y : Bool×Row n, (vertex u x.1 y.1 * monoAt u n x.2 y.2) ⊗ₖ (M y.1 * chain M (rowWord n y.2))
    rw [ih,Fintype.sum_prod_type]
    simp only [colorV,Matrix.mul_kronecker_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]

theorem row_observable (M : Bool→Mat ι K) (u : K) (n : ℕ) (x : Row n) :
    (chain (colorV M u) (rowWord n x)).trace =
    ∑ y : Row n, transfer u n x y * (chain M (rowWord n y)).trace := by
  rw [row_contraction, Matrix.trace_sum]
  simp only [Matrix.trace_kronecker,transfer]

/-- Normal crossing and the marked (identity instead of permutation) crossing. -/
def crossing (M : Bool→Mat ι K) (p : Bool) : Strip ι K :=
  fun a b=>if b.1=p then M a.1 a.2 b.2 else 0
def marked (M : Bool→Mat ι K) (p : Bool) : Strip ι K :=
  (1:Aux K) ⊗ₖ M p

theorem colorV_deform (M : Bool→Mat ι K) (u : K) (p : Bool) :
    colorV M u p=crossing M p + u • marked M p := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> cases p <;>
    simp [colorV,vertex,marked,crossing,Matrix.kronecker_apply,Fintype.sum_bool,Matrix.one_apply,
      Matrix.add_apply,Matrix.smul_apply,add_mul] <;> ring

/-- Move the marked crossing across the preceding ordinary crossing. It swaps
the two incoming physical letters, with no approximation and with both ends open. -/
theorem move_mark (M : Bool→Mat ι K) (p q : Bool) :
    crossing M p * marked M q=crossing M q * crossing M p := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> cases p <;> cases q <;>
    simp [marked,crossing,Matrix.kronecker_apply,Matrix.mul_apply,Fintype.sum_prod_type,
      Fintype.sum_bool,Matrix.one_apply]

/-- Open unmarked row with an arbitrary color matrix inserted after the first letter. -/
def carrier (M : Bool→Mat ι K) (A : Mat ι K) (p : Bool) : Strip ι K :=
  fun a b=>if b.1=p then (M a.1 * A) a.2 b.2 else 0

theorem cross_carrier (M : Bool→Mat ι K) (A : Mat ι K) (p q : Bool) :
    crossing M p * carrier M A q=carrier M (M p*A) q := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases b <;> cases p <;> cases q <;>
    simp [crossing,carrier,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]

theorem row_last (M : Bool→Mat ι K) (s : Word) (p : Bool) :
    chain (crossing M) (s++[p])=carrier M (chain M s) p := by
  induction s with
  | nil =>
    ext a b
    simp [chain,crossing,carrier]
  | cons q s ih =>
    simp only [List.cons_append,chain,ih,cross_carrier]

theorem carrier_trace (M : Bool→Mat ι K) (A : Mat ι K) (p : Bool) :
    (carrier M A p).trace=(A * M p).trace := by
  rw [Matrix.trace_mul_comm]
  cases p <;> simp [carrier,Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fintype.sum_bool]

theorem zero_trace (M : Bool→Mat ι K) (s : Word) (h : s ≠ []) :
    (chain (crossing M) s).trace=(chain M s).trace := by
  induction s using List.reverseRecOn with
  | nil=>exact (h rfl).elim
  | append_singleton s p _=>rw [row_last,carrier_trace,chain_append];simp [chain]

theorem transfer_zero_on_traces (M : Bool→Mat ι K) (n : ℕ) (x : Row (n+1)) :
    (∑ y : Row (n+1), transfer (0:K) (n+1) x y * (chain M (rowWord (n+1) y)).trace)=
    (chain M (rowWord (n+1) x)).trace := by
  rw [←row_observable]
  have h : colorV M 0=crossing M := by funext p;simp [colorV_deform]
  rw [h,zero_trace M _ (by simp [rowWord])]

end AdS5CFT4.Perturbative.XXX
#print axioms AdS5CFT4.Perturbative.XXX.transfer_zero_on_traces
#print axioms AdS5CFT4.Perturbative.XXX.move_mark
