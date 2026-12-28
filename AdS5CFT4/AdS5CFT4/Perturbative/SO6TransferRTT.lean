import AdS5CFT4.Perturbative.SO6RMatrixAction
import Mathlib.Algebra.Polynomial.Eval.Defs
/-! # Actual finite periodic SO(6) transfer rows commute.
Reuse the algebraic row-transport construction common to the earlier
XXX chain; the local six-dimensional RLL, trace channel and inversion
here come from the actual full SO(6) R operator, not from XXX.
At exceptional spectral differences work over a formal polynomial
parameter and evaluate after proving commutation. -/
namespace AdS5CFT4.Perturbative.SO6R
open Matrix
open scoped BigOperators Kronecker
set_option linter.unusedSimpArgs false
def Row : ℕ → Type
  | 0=>Unit
  | n+1=>F×Row n
instance rowFinite : (n : ℕ) → Fintype (Row n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := rowFinite n; inferInstanceAs (Fintype (F×Row n))
instance rowDecidable : (n : ℕ) → DecidableEq (Row n)
  | 0=>inferInstanceAs (DecidableEq Unit)
  | n+1=>letI := rowDecidable n;inferInstanceAs (DecidableEq (F×Row n))
variable {K : Type*} [CommRing K]
def monoAt (u : K) : (n : ℕ) → Row n → Row n → Aux K
  | 0,_,_=>1
  | n+1,x,y=>vertex u x.1 y.1*monoAt u n x.2 y.2
def transfer (u : K) (n : ℕ) : Matrix (Row n) (Row n) K := fun x y=>(monoAt u n x y).trace
def rowA (u v : K) (n : ℕ) (x y : Row n) : Both K :=
  ∑ z : Row n,(monoAt u n x z) ⊗ₖ (monoAt v n z y)
def rowB (u v : K) (n : ℕ) (x y : Row n) : Both K :=
  ∑ z : Row n,(monoAt u n z y) ⊗ₖ (monoAt v n x z)
theorem rowA_step (u v : K) (n : ℕ) (x y : Row (n+1)) :
    rowA u v (n+1) x y = localA u v x.1 y.1*rowA u v n x.2 y.2 := by
  unfold rowA localA
  change (∑ z : F×Row n,_:Both K)=_
  rw [Fintype.sum_prod_type]
  simp only [monoAt,Matrix.mul_kronecker_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
theorem rowB_step (u v : K) (n : ℕ) (x y : Row (n+1)) :
    rowB u v (n+1) x y = localB u v x.1 y.1*rowB u v n x.2 y.2 := by
  unfold rowB localB
  change (∑ z : F×Row n,_:Both K)=_
  rw [Fintype.sum_prod_type]
  simp only [monoAt,Matrix.mul_kronecker_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
theorem RTT (u v : K) (n : ℕ) (x y : Row n) :
    auxR (u-v)*rowA u v n x y=rowB u v n x y*auxR (u-v) := by
  induction n with
  | zero =>
    change auxR (u-v)*(∑ _ : Unit,(1:Aux K) ⊗ₖ (1:Aux K))=(∑ _ : Unit,(1:Aux K) ⊗ₖ (1:Aux K))*auxR (u-v)
    simp [Matrix.one_kronecker_one]
  | succ n ih =>
    rw [rowA_step,rowB_step,←Matrix.mul_assoc,local_RLL,Matrix.mul_assoc,ih,←Matrix.mul_assoc]
theorem trace_rowA (u v : K) (n : ℕ) (x y : Row n) :
    (rowA u v n x y).trace=(transfer u n*transfer v n) x y := by
  simp [rowA,Matrix.trace_sum,Matrix.trace_kronecker,Matrix.mul_apply,transfer]
theorem trace_rowB (u v : K) (n : ℕ) (x y : Row n) :
    (rowB u v n x y).trace=(transfer v n*transfer u n) x y := by
  simp [rowB,Matrix.trace_sum,Matrix.trace_kronecker,Matrix.mul_apply,transfer,mul_comm]
def invertScalar (d:K):K:=(1-d^2)*(4-d^2)
theorem transfer_generic [IsDomain K] (u v : K) (n : ℕ) (h : invertScalar (u-v)≠0) :
    transfer u n*transfer v n=transfer v n*transfer u n := by
  ext x y
  apply mul_left_cancel₀ h
  rw [←trace_rowA,←trace_rowB]
  let d := u-v
  have rev : auxR d*auxR (-d)=invertScalar d • (1:Both K) := by simpa [invertScalar] using aux_inversion (-d)
  have direct : auxR (-d)*auxR d=invertScalar d • (1:Both K) :=by simpa [invertScalar] using aux_inversion d
  calc
    _ = ((auxR (-d)*auxR d)*rowA u v n x y).trace := by rw [direct,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul];rfl
    _ = (auxR (-d)*(rowB u v n x y*auxR d)).trace := by rw [Matrix.mul_assoc,RTT]
    _ = ((auxR d*auxR (-d))*rowB u v n x y).trace := by
      rw [←Matrix.mul_assoc,Matrix.trace_mul_comm (auxR (-d)*rowB u v n x y),←Matrix.mul_assoc]
    _ = _ := by rw [rev,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul];rfl
variable {S : Type*} [CommRing S]
theorem map_vertex (f : K →+* S) (u : K) (p q : F) : (vertex u p q).map f=vertex (f u) p q := by
  ext a b
  simp [vertex_formula,apply_ite f,show f (2:K)=2 from map_ofNat f 2]
theorem map_mono (f : K →+* S) (u : K) (n : ℕ) (x y : Row n) :
    (monoAt u n x y).map f=monoAt (f u) n x y := by
  induction n with
  | zero => simp [monoAt]
  | succ n ih => simp [monoAt,Matrix.map_mul,ih,map_vertex]
theorem map_transfer (f : K →+* S) (u : K) (n : ℕ) : (transfer u n).map f=transfer (f u) n := by
  ext x y
  simp [transfer,AddMonoidHom.map_trace,map_mono]
theorem transfer_commute [IsDomain K] [CharZero K] (u v : K) (n : ℕ) :
    transfer u n*transfer v n=transfer v n*transfer u n := by
  let X : Polynomial K := Polynomial.X
  let V := Polynomial.C v
  have reg : invertScalar (X-V)≠0 := by
    intro h
    have c := congrArg (Polynomial.eval v) h
    simp [X,V,invertScalar] at c
  have H := congrArg (fun a : Matrix (Row n) (Row n) (Polynomial K)=>a.map (Polynomial.evalRingHom u))
    (transfer_generic X V n reg)
  change ((transfer X n*transfer V n).map (Polynomial.evalRingHom u)) = _ at H
  rw [Matrix.map_mul, Matrix.map_mul, map_transfer, map_transfer] at H
  simpa [X,V] using H
end AdS5CFT4.Perturbative.SO6R
#print axioms AdS5CFT4.Perturbative.SO6R.RTT
#print axioms AdS5CFT4.Perturbative.SO6R.transfer_commute
