import AdS5CFT4.Perturbative.RationalRMatrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Actual finite periodic XXX transfer matrices commute

The matrix entry closes the auxiliary spin after multiplying one concrete
fundamental R per physical site. The two auxiliary matrices are transported
through the *entire* row via local RLL. At singular auxiliary differences,
a polynomial-identity argument replaces illicit division. -/
namespace AdS5CFT4.Perturbative.XXX
open Matrix
open scoped BigOperators Kronecker
set_option linter.unusedSimpArgs false
def Row : ℕ → Type
  | 0=>Unit
  | n+1=>Bool×Row n
instance rowFinite : (n : ℕ) → Fintype (Row n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := rowFinite n; inferInstanceAs (Fintype (Bool×Row n))
instance rowDecidable : (n : ℕ) → DecidableEq (Row n)
  | 0=>inferInstanceAs (DecidableEq Unit)
  | n+1=>letI := rowDecidable n;inferInstanceAs (DecidableEq (Bool×Row n))

variable {K : Type*} [CommRing K]
abbrev Aux (K : Type*) := Matrix Bool Bool K
abbrev Both (K : Type*) := Matrix (Bool × Bool) (Bool × Bool) K

/-- Ordered matrix entries: auxiliary outgoing a, physical outgoing p;
incoming auxiliary b, physical incoming q. -/
def vertex (u : K) (p q : Bool) : Aux K := fun a b =>
  (if a=b ∧ p=q then u else 0)+(if a=q ∧ p=b then 1 else 0)
def auxR (u : K) : Both K := fun a b=>vertex u a.2 b.2 a.1 b.1

def localA (u v : K) (p q : Bool) : Both K := ∑ k : Bool,(vertex u p k) ⊗ₖ (vertex v k q)
def localB (u v : K) (p q : Bool) : Both K := ∑ k : Bool,(vertex u k q) ⊗ₖ (vertex v p k)

set_option maxHeartbeats 550000 in
theorem local_RLL (u v : K) (p q : Bool) : auxR (u-v)*localA u v p q=localB u v p q*auxR (u-v) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases p <;> cases q <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [auxR,localA,localB,vertex,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.kronecker_apply] <;> ring

theorem aux_inversion (u : K) : auxR (-u)*auxR u=(1-u^2) • (1:Both K) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [auxR,vertex,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.one_apply] <;> ring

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
  change (∑ z : Bool×Row n,_:Both K)=_
  rw [Fintype.sum_prod_type]
  simp only [monoAt,Matrix.mul_kronecker_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem rowB_step (u v : K) (n : ℕ) (x y : Row (n+1)) :
    rowB u v (n+1) x y = localB u v x.1 y.1*rowB u v n x.2 y.2 := by
  unfold rowB localB
  change (∑ z : Bool×Row n,_:Both K)=_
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

theorem transfer_generic [IsDomain K] (u v : K) (n : ℕ) (h : 1-(u-v)^2≠0) :
    transfer u n*transfer v n=transfer v n*transfer u n := by
  ext x y
  apply mul_left_cancel₀ h
  rw [←trace_rowA,←trace_rowB]
  let d := u-v
  have rev : auxR d*auxR (-d)=(1-d^2) • (1:Both K) := by simpa using aux_inversion (-d)
  calc
    _ = ((auxR (-d)*auxR d)*rowA u v n x y).trace := by rw [aux_inversion,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul];rfl
    _ = (auxR (-d)*(rowB u v n x y*auxR d)).trace := by rw [Matrix.mul_assoc,RTT]
    _ = ((auxR d*auxR (-d))*rowB u v n x y).trace := by
      rw [←Matrix.mul_assoc,Matrix.trace_mul_comm (auxR (-d)*rowB u v n x y),←Matrix.mul_assoc]
    _ = _ := by rw [rev,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul];rfl

variable {S : Type*} [CommRing S]
theorem map_vertex (f : K →+* S) (u : K) (p q : Bool) : (vertex u p q).map f=vertex (f u) p q := by
  ext a b
  simp [vertex,apply_ite f]
theorem map_mono (f : K →+* S) (u : K) (n : ℕ) (x y : Row n) :
    (monoAt u n x y).map f=monoAt (f u) n x y := by
  induction n with
  | zero => simp [monoAt]
  | succ n ih => simp [monoAt,Matrix.map_mul,ih,map_vertex]

theorem map_transfer (f : K →+* S) (u : K) (n : ℕ) : (transfer u n).map f=transfer (f u) n := by
  ext x y
  simp [transfer,AddMonoidHom.map_trace,map_mono]

/-- No exclusion of coincident or singularly separated spectral parameters.
At polynomial variable X, 1−(X−v)² is nonzero since its value at v is one. -/
theorem transfer_commute [IsDomain K] (u v : K) (n : ℕ) :
    transfer u n*transfer v n=transfer v n*transfer u n := by
  let X : Polynomial K := Polynomial.X
  let V := Polynomial.C v
  have reg : (1:Polynomial K)-(X-V)^2≠0 := by
    intro h
    have c := congrArg (Polynomial.eval v) h
    simp [X,V] at c
  have H := congrArg (fun a : Matrix (Row n) (Row n) (Polynomial K)=>a.map (Polynomial.evalRingHom u))
    (transfer_generic X V n reg)
  change ((transfer X n*transfer V n).map (Polynomial.evalRingHom u)) = _ at H
  rw [Matrix.map_mul, Matrix.map_mul, map_transfer, map_transfer] at H
  simpa [X,V] using H

end AdS5CFT4.Perturbative.XXX
#print axioms AdS5CFT4.Perturbative.XXX.RTT
#print axioms AdS5CFT4.Perturbative.XXX.transfer_commute
