import AdS5CFT4.Perturbative.GiantCuntzSymmetricCorrection

/-! Literal three-loop projector color matrix of Dzienkowski
1507.01595 §4 Eq.(4.5),(4.6),(4.8). The replacement of boundary
giant operators by c-numbers at three loops is an explicit
physical source assumption; it is not derived from arbitrary
nonplanar three-loop color graphs. Its quadratic value is
independently computed from all six original components. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz
open Complex Matrix
open scoped ComplexConjugate

def threeMatrix:Matrix (Fin 6) (Fin 6) ℂ:=
  !![4,-8,2,2,0,0;-8,15,-3,-3,-1,0;2,-3,1,1,-3,2;2,-3,1,1,-3,2;0,-1,-3,-3,15,-8;0,0,2,2,-8,4]

def threeVector(z d:ℂ):Fin 6→ℂ:=![(z+d)^2,(z+d)*z,(z+d)*(z-d),z^2,z*(z-d),(z-d)^2]
def threeDirection:Fin 6→ℂ:=![2,-5,3,3,-5,2]

theorem actual_matrix_product(z d:ℂ):
    threeMatrix *ᵥ threeVector z d=fun i=>d^2*threeDirection i:=by
  funext i
  fin_cases i <;>
    simp [threeMatrix,threeVector,threeDirection,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem actual_three_matrix_form(z d:ℂ):
    (fun i=>conj (threeVector z d i)) ⬝ᵥ (threeMatrix *ᵥ threeVector z d)=(‖d‖^4:ℝ):=by
  rw [actual_matrix_product]
  simp [dotProduct,threeVector,threeDirection,Fin.sum_univ_succ]
  push_cast
  have A:(d*conj d)^2=(‖d‖:ℂ)^4:=by rw [Complex.mul_conj'];push_cast;ring
  linear_combination A

#print axioms actual_matrix_product
#print axioms actual_three_matrix_form

namespace OneSlot
def oneSite(a:ℝ)(j:ℕ)(f:S):S:=if j=0 then fun n=>-(a:ℂ)*f n else if j=1 then lower f else fun n=>(a:ℂ)*f n
def vecPair(a:ℝ)(j:Fin 6)(f:S):S:=
  ![oneSite a 2 (oneSite a 2 f),oneSite a 2 (oneSite a 1 f),oneSite a 2 (oneSite a 0 f),
    oneSite a 1 (oneSite a 1 f),oneSite a 1 (oneSite a 0 f),oneSite a 0 (oneSite a 0 f)] j

theorem vec_pair_vacuum(a:ℝ)(j:Fin 6)(n:ℕ):
    vecPair a j (ket 0) n=threeVector 0 (a:ℂ) j*ket 0 n:=by
  fin_cases j <;> cases n <;> simp [vecPair,oneSite,lower,ket,threeVector,pow_two] <;> ring

def projectorExpectation(a:ℝ):ℂ:=
  (fun i=>conj (vecPair a i (ket 0) 0)) ⬝ᵥ
    (threeMatrix *ᵥ (fun j=>p0 (vecPair a j (ket 0)) 0))

theorem selected_projector(a:ℝ):
    projectorExpectation a=(a:ℂ)^4:=by
  unfold projectorExpectation
  simp only [p0,if_true,vec_pair_vacuum,ket,one_mul,mul_one]
  rw [actual_three_matrix_form]
  simp [Complex.norm_real,Real.norm_eq_abs]
  have H:|a|^4=a^4:=by rw [show 4=2*2 by decide,pow_mul,sq_abs,pow_mul]
  exact_mod_cast H

def cubicBondExpectation(a:ℝ):ℂ:=
  firstAdj a (firstAdj a (firstAdj a (firstBond a (firstBond a (firstBond a (ket 0)))))) 0+
  nextAdj a (nextAdj a (nextAdj a (nextBond a (nextBond a (nextBond a (ket 0)))))) 0

theorem cubic_bond(a:ℝ):cubicBondExpectation a=2*(a:ℂ)^6:=by
  norm_num [cubicBondExpectation,firstAdj,firstBond,nextAdj,nextBond,lower,raise,ket] <;> ring

/-- Third-difference term vanishes identically for a one-site chain:
its index range 1,…,k−1 is empty. The primitive third-order
expectation and actual second-order perturbative mixing term are
both retained. -/
theorem actual_third_cancellation(a:ℝ):
    (cubicBondExpectation a+projectorExpectation a)/16+h2 a (firstCorrection a) 0= (a:ℂ)^6/8:=by
  rw [cubic_bond,selected_projector,response_energy]
  ring

#print axioms selected_projector
#print axioms actual_third_cancellation
end OneSlot
end AdS5CFT4.Perturbative.GiantCuntz
