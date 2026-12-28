import AdS5CFT4.Protected.QuadraticTraceSplit
/-! Holomorphic radial calculation on the actual full N² matrix entries.
Cross terms in the trace Laplacian join the two index loops; no generic
eigenvalue Jacobian or smooth diagonalization is presumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset AdS5CFT4.Protected.TraceSplit
open scoped BigOperators
def direction {N:ℕ}(k:ℕ)(F:P N):P N:=∑i:Fin N,∑j:Fin N,(mat N^k) i j*pderiv (i,j) F
def pair {N:ℕ}(F G:P N):P N:=∑i:Fin N,∑j:Fin N,pderiv (i,j) F*pderiv (j,i) G
theorem dir_add {N:ℕ}(k:ℕ)(F G:P N):direction k (F+G)=direction k F+direction k G:=by simp [direction,mul_add,sum_add_distrib]
theorem dir_mul {N:ℕ}(k:ℕ)(F G:P N):direction k (F*G)=direction k F*G+F*direction k G:=by
  have q(i j:Fin N):(mat N^k) i j*pderiv (i,j) (F*G)=
      ((mat N^k) i j*pderiv (i,j) F)*G+F*((mat N^k) i j*pderiv (i,j) G):=by rw [pderiv_mul];ring
  simp only [direction,q,sum_add_distrib,sum_mul,mul_sum]
theorem dir_constant {N:ℕ}(k:ℕ)(c:ℂ):direction k (C c:P N)=0:=by simp [direction,pderiv_C]
theorem dir_trace {N:ℕ}(k j:ℕ):
    direction k (tr N (j+1))=((j+1):ℕ) • tr N (k+j):=by
  unfold direction;simp_rw [derivative_trace,nsmul_eq_mul,mul_left_comm _ (↑(j+1):P N),←mul_sum]
  rw [tr,pow_add];rfl
theorem trace_zero(N:ℕ):tr N 0=(N:P N):=by simp [tr]
theorem dir_trace_zero(N k:ℕ):direction k (tr N 0)=0:=by
  rw [trace_zero,show (N:P N)=C (N:ℂ) by simp,dir_constant]
theorem sym_pair {N:ℕ}(F G:P N):pair F G=pair G F:=by
  unfold pair;rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem matrix_lap_product {N:ℕ}(F G:P N):
    lap (F*G)=lap F*G+F*lap G+2*pair F G:=by
  have q(i j:Fin N):pderiv (j,i) (pderiv (i,j) (F*G))=
    pderiv (j,i) (pderiv (i,j) F)*G+F*pderiv (j,i) (pderiv (i,j) G)+
    pderiv (i,j) F*pderiv (j,i) G+pderiv (i,j) G*pderiv (j,i) F:=by simp only [pderiv_mul,map_add];ring
  unfold lap;simp only [q,sum_add_distrib,←sum_mul,←mul_sum]
  change _+_+pair F G+pair G F=_
  rw [sym_pair G F];ring
theorem paired_trace {N:ℕ}(F:P N)(k:ℕ):
    pair F (tr N (k+1))=(k+1:ℕ) • direction k F:=by
  unfold pair direction;simp only [derivative_trace,nsmul_eq_mul,mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem cut_trace(N k:ℕ):
    lap (tr N (k+1))=(k+1:ℕ) • ∑j∈range k,tr N j*tr N (k-1-j):=by
  cases k with
  | zero=>
    have e (i j:Fin N):pderiv (i,j) (tr N 1)=(if j=i then 1 else 0:P N):=by
      have v:=derivative_trace (N:=N) i j 0;simpa [Matrix.one_apply] using v
    unfold lap;simp only [e];simp [apply_ite (pderiv _),pderiv_one]
  | succ n=>exact cut n
#print axioms matrix_lap_product
#print axioms dir_trace
end AdS5CFT4.Moduli.LLM.Radial
