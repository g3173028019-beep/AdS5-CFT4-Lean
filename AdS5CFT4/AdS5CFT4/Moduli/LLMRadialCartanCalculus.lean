import AdS5CFT4.Moduli.LLMRadialVandermonde
/-! Independent Cartan-side differential response, including both
Vandermonde derivatives that are lost by naively substituting diagonal
matrices in the matrix Laplacian. All equalities are polynomial at
collisions. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open scoped BigOperators
def L {N:ℕ}(f:P N):P N:=∑i:Fin N,pderiv i (pderiv i f)
def grad {N:ℕ}(f g:P N):P N:=∑i:Fin N,pderiv i f*pderiv i g
theorem cartan_add {N:ℕ}(f g:P N):L (f+g)=L f+L g:=by simp [L,sum_add_distrib]
theorem L_C {N:ℕ}(c:ℂ):L (C c:P N)=0:=by simp [L,pderiv_C]
theorem cartan_product {N:ℕ}(f g:P N):L (f*g)=L f*g+f*L g+2*grad f g:=by
  have q(i:Fin N):pderiv i (pderiv i (f*g))=
    pderiv i (pderiv i f)*g+f*pderiv i (pderiv i g)+2*(pderiv i f*pderiv i g):=by simp only [pderiv_mul,map_add];ring
  simp only [L,grad,q,sum_add_distrib,sum_mul,mul_sum]
theorem v_product {N:ℕ}(k:ℕ)(f g:P N):v k (f*g)=v k f*g+f*v k g:=by
  have q(i:Fin N):(X i:P N)^k*pderiv i (f*g)=((X i)^k*pderiv i f)*g+f*((X i)^k*pderiv i g):=by rw [pderiv_mul];ring
  simp only [v,q,sum_add_distrib,sum_mul,mul_sum]
theorem v_add {N:ℕ}(k:ℕ)(f g:P N):v k (f+g)=v k f+v k g:=by simp [v,mul_add,sum_add_distrib]
theorem v_constant {N:ℕ}(k:ℕ)(c:ℂ):v k (C c:P N)=0:=by simp [v,pderiv_C]
theorem singleDer(N d:ℕ)(i:Fin N):
    pderiv i (monomialTrace N d)=(d:ℕ) • (X i:P N)^(d-1):=by
  unfold monomialTrace;rw [map_sum,sum_eq_single i]
  · rw [Derivation.leibniz_pow,pderiv_X_self];simp
  · intro j _ ne;rw [Derivation.leibniz_pow,pderiv_X_of_ne ne];simp
  · simp
theorem v_trace(N k j:ℕ):v k (monomialTrace N (j+1))=(j+1:ℕ) • monomialTrace N (k+j):=by
  unfold v monomialTrace;simp_rw [show (∑i:Fin N,(X i:P N)^(j+1))=monomialTrace N (j+1) by rfl,
    singleDer,Nat.add_sub_cancel,nsmul_eq_mul];rw [mul_sum];apply sum_congr rfl;intro i _;rw [pow_add];ring
theorem v_trace_zero(N k:ℕ):v k (monomialTrace N 0)=0:=by simp [v,singleDer]
theorem grad_trace {N:ℕ}(f:P N)(k:ℕ):grad f (monomialTrace N (k+1))=(k+1:ℕ) • v k f:=by
  unfold grad v;simp only [singleDer,Nat.add_sub_cancel,nsmul_eq_mul,mul_sum];apply sum_congr rfl;intro i _;ring
theorem L_trace(N k:ℕ):L (monomialTrace N (k+1))=(k+1:ℕ) • (k • monomialTrace N (k-1)):=by
  unfold L;simp only [singleDer,Nat.add_sub_cancel,map_nsmul,Derivation.leibniz_pow,pderiv_X_self,smul_eq_mul,mul_one,nsmul_eq_mul]
  simp [monomialTrace,mul_sum]
theorem derivative_wrapped {N:ℕ}(f:P N)(k:ℕ):
    L ((sea N*f)*monomialTrace N (k+1))= L (sea N*f)*monomialTrace N (k+1)+
      sea N*(f*((k+1:ℕ) • ∑j∈range k,monomialTrace N j*monomialTrace N (k-1-j))+
        (2*(k+1):ℕ) • v k f):=by
  rw [cartan_product,grad_trace,L_trace,v_product,sea_drift,split_pair]
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat];ring
#print axioms derivative_wrapped
end AdS5CFT4.Moduli.LLM.Radial
