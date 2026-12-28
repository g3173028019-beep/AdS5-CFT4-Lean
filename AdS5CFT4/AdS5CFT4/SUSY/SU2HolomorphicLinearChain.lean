import AdS5CFT4.SUSY.SU2HolomorphicPauliBasis

/-! Exact rectangular linear-coordinate chain rule on
actual polynomials. This is needed because the traceless
Pauli chart has three color coordinates while the original
unconstrained matrix has four independently differentiated
entries. No inverse to a singular projection is presumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Finset
open scoped BigOperators

section Rectangular
variable {α β:Type*}[Fintype α][DecidableEq α][Fintype β][DecidableEq β]

def linearImage (T:α→β→ℂ)(i:α):MvPolynomial β ℂ:=∑j,C (T i j)*X j
def substitute (T:α→β→ℂ):MvPolynomial α ℂ→ₐ[ℂ]MvPolynomial β ℂ:=aeval (linearImage T)
def direction (T:α→β→ℂ)(j:β)(p:MvPolynomial α ℂ):MvPolynomial α ℂ:=
  ∑i,C (T i j)*pderiv i p

lemma linear_image_deriv (T:α→β→ℂ)(i:α)(j:β):pderiv j (linearImage T i)=C (T i j):=by
  simp [linearImage,pderiv_C_mul,pderiv_X,Pi.single_apply,mul_ite]

lemma direction_mul(T:α→β→ℂ)(j:β)(p q:MvPolynomial α ℂ):
    direction T j (p*q)=direction T j p*q+p*direction T j q:=by
  have E (i:α):C (T i j)*(pderiv i p*q+p*pderiv i q)=
      (C (T i j)*pderiv i p)*q+p*(C (T i j)*pderiv i q):=by ring
  simp only [direction,pderiv_mul,E,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

lemma direction_X (T:α→β→ℂ)(j:β)(i:α):direction T j (X i)=C (T i j):=by
  simp [direction,pderiv_X,Pi.single_apply,mul_ite]

theorem rectangular_chain(T:α→β→ℂ)(j:β)(p:MvPolynomial α ℂ):
    pderiv j (substitute T p)=substitute T (direction T j p):=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [substitute,direction]
  | add p q hp hq=>
    simp [direction,map_add,mul_add,sum_add_distrib] at hp hq ⊢
    rw [hp,hq]
  | mul_X p i hp=>
    rw [map_mul,pderiv_mul,hp,show substitute T (X i)=linearImage T i by simp [substitute],
      linear_image_deriv,direction_mul,direction_X,map_add,map_mul,map_mul]
    simp [substitute]
    
/-- Two original derivatives pulled back to the smaller
coordinate ring, before evaluating a color contraction. -/
theorem rectangular_second_chain(T:α→β→ℂ)(j k:β)(p:MvPolynomial α ℂ):
    pderiv k (pderiv j (substitute T p))=
      substitute T (∑u:α,∑v:α,C (T u j*T v k)*pderiv v (pderiv u p)):=by
  rw [rectangular_chain,rectangular_chain]
  apply congrArg (substitute T)
  unfold direction
  simp only [map_sum,pderiv_C_mul,mul_sum,map_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

end Rectangular

#print axioms rectangular_chain
#print axioms rectangular_second_chain
end AdS5CFT4.SUSY.SU2Holomorphic
