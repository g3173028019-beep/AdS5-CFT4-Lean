import AdS5CFT4.Moduli.LLMRadialReduction
/-! The Vandermonde changes the word-raising generator by a first-moment
creation term. Its independently measured fermionic adjoint subtracts
the center annihilator with the same real coefficient. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open scoped BigOperators ComplexConjugate
def g(N:ℕ):ℂ:=(N:ℂ)-1
def CartW {N:ℕ}(F:P N):P N:=v 2 F-C (g N)*(monomialTrace N 1*F)
def cback {N:ℕ}(F:P N):P N:=∑i:Fin N,X i*pderiv i (pderiv i F)
def CartLower {N:ℕ}(F:P N):P N:=cback F-C (g N)*v 0 F
theorem sea_shift(N:ℕ):v 2 (sea N)=sea N*(C (g N)*monomialTrace N 1):=by
  rw [sea_drift];congr 1
  apply mul_left_cancel₀ (show (2:P N)≠0 by norm_num)
  have s:=split_pair N 2
  simp only [sum_range_succ,sum_range_zero,zero_add] at s
  norm_num [trace_zero_cartan] at s
  simp only [g,map_sub,map_natCast,map_one]
  linear_combination -s
theorem sea_center(N:ℕ):v 0 (sea N)=0:=by
  rw [sea_drift];simp [joinCartan,AdS5CFT4.Localization.MatrixVectorField.A,AdS5CFT4.Localization.MatrixVectorField.G,cMap]
theorem lift_cartan_W(N:ℕ)(q:Letters):CartW (sea N*E N q)=sea N*E N (J 2 q):=by
  rw [CartW,v_product,sea_shift,cartan_direction];ring
theorem lift_cartan_center(N:ℕ)(q:Letters):v 0 (sea N*E N q)=sea N*E N (J 0 q):=by
  rw [v_product,sea_center,zero_mul,zero_add,cartan_direction]
theorem cartan_measure_D {N:ℕ}(i:Fin N)(F G:P N):
    Gaussian.inner (pderiv i F) G=Gaussian.inner F (X i*G):=by rw [←inner_conj,←actual_adjoint,inner_conj]
theorem cartan_v_adjoint {N:ℕ}(F G:P N):Gaussian.inner (v 2 F) G=Gaussian.inner F (cback G):=by
  unfold v cback;simp only [pow_two,mul_assoc,inner_sum_left,inner_sum_right,actual_adjoint,cartan_measure_D]
theorem cartan_p_adjoint {N:ℕ}(F G:P N):Gaussian.inner (monomialTrace N 1*F) G=Gaussian.inner F (v 0 G):=by
  simp [monomialTrace,v,sum_mul,inner_sum_left,inner_sum_right,actual_adjoint]
theorem cart_W_adjoint {N:ℕ}(F G:P N):Gaussian.inner (CartW F) G=Gaussian.inner F (CartLower G):=by
  rw [CartW,CartLower,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,cartan_v_adjoint,scalar_left,scalar_right,cartan_p_adjoint];simp [g]
theorem L_sum {N:ℕ}{A:Type*}(s:Finset A)(F:A→P N):L (∑a∈s,F a)=∑a∈s,L (F a):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [L]
  | insert a s n ih=>rw [sum_insert n,sum_insert n,cartan_add,ih]
theorem L_X {N:ℕ}(i:Fin N)(F:P N):L (X i*F)=X i*L F+2*pderiv i F:=by
  rw [cartan_product];simp [L,grad,pderiv_X,Pi.single_apply,apply_ite (pderiv _),ite_mul]
theorem L_D {N:ℕ}(i:Fin N)(F:P N):L (pderiv i F)=pderiv i (L F):=by
  unfold L;rw [map_sum];apply sum_congr rfl;intro a _
  rw [pderiv_comm a i,pderiv_comm a i]
theorem L_sub {N:ℕ}(F G:P N):L (F-G)=L F-L G:=by simp [L,sum_sub_distrib]
theorem L_v {N:ℕ}(F:P N):L (v 2 F)=v 2 (L F)+4*cback F+2*v 0 F:=by
  have b(i:Fin N):L ((X i:P N)^2*pderiv i F)=
    X i^2*pderiv i (L F)+4*(X i*pderiv i (pderiv i F))+2*pderiv i F:=by
    simp only [pow_two,mul_assoc,L_X,L_D,pderiv_mul,pderiv_X_self,mul_one];ring
  simp only [v,L_sum,b,cback,pow_zero,one_mul,sum_add_distrib,←mul_sum]
theorem L_p {N:ℕ}(F:P N):L (monomialTrace N 1*F)=monomialTrace N 1*L F+2*v 0 F:=by
  simp only [monomialTrace,pow_one,sum_mul,L_sum,L_X,sum_add_distrib,←mul_sum,v,pow_zero,one_mul]
theorem true_cartan_lower {N:ℕ}(F:P N):
    L (CartW F)-CartW (L F)-(2*(N:P N))*v 0 F=4*CartLower F:=by
  simp only [CartW,CartLower,L_sub,L_v,g,map_sub,map_natCast,map_one]
  have e(c:ℂ)(G:P N):L (C c*G)=C c*L G:=by rw [mul_comm (C c),escale,mul_comm]
  rw [←map_natCast C N,←map_one C,←map_sub,e,L_p];simp;ring
#print axioms lift_cartan_W
#print axioms cart_W_adjoint
#print axioms true_cartan_lower
end AdS5CFT4.Moduli.LLM.Radial
