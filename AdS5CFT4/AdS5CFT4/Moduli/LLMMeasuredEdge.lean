import AdS5CFT4.Moduli.LLMEdgeResponses
import AdS5CFT4.Moduli.LLMTracePolynomial
/-! Full upward spectral weight is an integral of the *actual*
excited N-particle polynomial. The conjugate density is its
Bargmann derivative, not independently assigned a downward
transition table. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open MvPolynomial Finset MeasureTheory Ginibre
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient
open AdS4CFT3.D4FluxActualSchurSignedPowerTransition
open AdS4CFT3.D4FluxActualSchurCrossingParity (landing)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS5CFT4.Protected AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate BigOperators
theorem plift {N:ℕ}(m:GNO N)(d:ℕ):
    monomialTrace N d*numerator (fill m).val=∑i:Fin N,if h:Valid m d i then
      C (coefficient m d i)*numerator (sortedOccupation m d i h).val else 0:=by
  classical
  apply MvPolynomial.funext;intro x
  rw [map_mul,map_sum,eval_num,monomialTrace,map_sum]
  simp only [map_pow,eval_X];change levelTrace d x*_=_
  rw [wave_shift];apply sum_congr rfl;intro i _
  by_cases h:Valid m d i <;>simp [h,coefficient,eval_num]
theorem hop_polys {N:ℕ}(u v:Occupation N)(d:ℕ):
    Gaussian.inner (numerator v.val) (monomialTrace N d*numerator u.val)=hop u v d:=by
  unfold Gaussian.inner hop; simp [monomialTrace,eval_num,levelTrace]
theorem scalar_left {N:ℕ}(a:ℂ)(f g:P N):
    Gaussian.inner (C a*f) g=conj a*Gaussian.inner f g:=by
  unfold Gaussian.inner;simp only [map_mul,eval_C,mul_assoc,integral_const_mul]
theorem complete_up {N:ℕ}(m:GNO N){d:ℕ}(hd:0<d):
    let F:=monomialTrace N d*numerator (fill m).val
    Gaussian.inner F F=(metric (fill m):ℂ)*((plusStrength (univ.image (fill m).val) d:ℝ):ℂ):=by
  classical
  dsimp only
  conv_lhs=>lhs;rw [plift]
  rw [inner_sum_left,plusStrength,sum_image (fun a _ b _ e↦(fill m).property.injective e)]
  rw [Complex.ofReal_sum,mul_sum];apply sum_congr rfl;intro i _
  have hn:((fill m).val i+d∈univ.image (fill m).val) ↔ ¬Valid m d i:=by
    rw [vacancy m hd];simp [Finset.mem_image,Set.mem_range]
  by_cases h:Valid m d i
  · rw [dif_pos h,scalar_left,hop_polys,single_hop m hd i h,if_neg (fun v↦hn.mp v h)]
    simp only [coefficient,map_pow,map_neg,map_one,←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,
      metric_ratio,Complex.ofReal_mul]
  · simp [h,hn,Gaussian.inner]

def lower {N:ℕ}(d:ℕ)(F:P N):P N:=∑j:Fin N,(pderiv j)^[d] F
theorem power_adjoint {N:ℕ}(j:Fin N)(d:ℕ)(F G:P N):
    Gaussian.inner (X j^d*F) G=Gaussian.inner F ((pderiv j)^[d] G):=by
  induction d generalizing G with
  | zero=>simp
  | succ d ih=>
    rw [pow_succ',mul_assoc,actual_adjoint,ih,Function.iterate_succ_apply]
theorem measured_lower {N:ℕ}(d:ℕ)(F G:P N):
    Gaussian.inner (monomialTrace N d*F) G=Gaussian.inner F (lower d G):=by
  unfold monomialTrace lower;rw [sum_mul,inner_sum_left,inner_sum_right];simp_rw [power_adjoint]
theorem reverse_hop {N:ℕ}(u v:Occupation N)(d:ℕ):
    Gaussian.inner (numerator v.val) (lower d (numerator u.val))=conj (hop v u d):=by
  rw [←measured_lower,←hop_polys,inner_conj]
#print axioms complete_up
#print axioms reverse_hop
end AdS5CFT4.Moduli.LLM.Edge
