import AdS5CFT4.Localization.JacobiRankCoefficient
import AdS5CFT4.Localization.JacobiRankNumeratorDeriv
import AdS5CFT4.Localization.JacobiRankDenominator
/-! # Complete selected source jets of the actual finite Jacobi B_N
Use the genuine literal polynomial coefficient identity, the verified
coefficientwise differentiation, and the exact scalar denominator.
The regular t=1 point is handled separately by continuity.
-/
noncomputable section
open Real Polynomial Filter
open scoped Topology
namespace AdS5CFT4.Localization.JacobiRank
abbrev jacB:=DGWRankPolynomial.B

theorem B_shape(n:ℕ){t:ℝ}(H:2≤n)(T:t≠1):
    jacB n t=normInv n t*((P t)^(n-2)*V (n:ℝ) t).coeff n:=by
  unfold jacB DGWRankPolynomial.B
  rw [DGWRankPolynomial.original_expression H T,V_coeff n t H]
  unfold DGWRankPolynomial.first DGWRankPolynomial.second normInv
  simp only [eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_C,eval_one,div_eq_mul_inv]
  ring

def c0 (m:ℕ)(t:ℝ):ℝ:=(numeratorF m t).coeff (m+4)
def c1 (m:ℕ)(t:ℝ):ℝ:=(numeratorF1 m t).coeff (m+4)
def c2 (m:ℕ)(t:ℝ):ℝ:=(numeratorF2 m t).coeff (m+4)

def B1(m:ℕ)(t:ℝ):ℝ:=normInv (m+4) t*(c1 m t-delta (m+4) t*c0 m t)
def B2(m:ℕ)(t:ℝ):ℝ:=normInv (m+4) t*(c2 m t-2*delta (m+4) t*c1 m t+
    ((delta (m+4) t)^2-delta1 (m+4) t)*c0 m t)

theorem B0_eq(m:ℕ){t:ℝ}(H:t≠1):
    jacB (m+4) t=normInv (m+4) t*c0 m t:=by
  rw [B_shape _ (by omega) H,c0,numeratorF,show m+4-2=m+2 by omega]
  push_cast
  rfl

theorem B_first(m:ℕ){t:ℝ}(T:0<t)(H:t≠1):
    HasDerivAt (jacB (m+4)) (B1 m t) t:=by
  have A:HasDerivAt (c0 m) (c1 m t) t:=numeratorF_D m t _
  have E:jacB (m+4)=ᶠ[𝓝 t](fun x↦normInv (m+4) x*c0 m x):=by
    filter_upwards [IsOpen.eventually_mem isOpen_compl_singleton (show t∈({1}:Set ℝ)ᶜ from H)] with x X
    exact B0_eq m X
  apply ((normInv_D (m+4) T H).mul A |>.congr_deriv (by unfold B1;ring)).congr_of_eventuallyEq E

theorem B1_D(m:ℕ){t:ℝ}(T:0<t)(H:t≠1):HasDerivAt (B1 m) (B2 m t) t:=by
  have A:HasDerivAt (c0 m) (c1 m t) t:=numeratorF_D m t _
  have B:HasDerivAt (c1 m) (c2 m t) t:=numeratorF1_D m t _
  have D:=delta_D (m+4) T H
  have E:=normInv_D (m+4) T H
  unfold B1
  apply (E.mul (B.sub (D.mul A))).congr_deriv
  unfold B2
  simp only [Pi.sub_apply,Pi.mul_apply]
  ring

theorem B_L(m:ℕ){t:ℝ}(T:0<t)(H:t≠1):
    t^2*deriv (deriv (jacB (m+4))) t+2*t*deriv (jacB (m+4)) t=
      normInv (m+4) t*(t^2*c2 m t+(2*t-2*t^2*delta (m+4) t)*c1 m t+
      (t^2*((delta (m+4) t)^2-delta1 (m+4) t)-2*t*delta (m+4) t)*c0 m t):=by
  have E:deriv (jacB (m+4))=ᶠ[𝓝 t] B1 m:=by
    filter_upwards [lt_mem_nhds T,IsOpen.eventually_mem isOpen_compl_singleton (show t∈({1}:Set ℝ)ᶜ from H)] with x X J
    exact (B_first m X J).deriv
  rw [E.deriv_eq,(B1_D m T H).deriv,(B_first m T H).deriv,B1,B2]
  ring

#print axioms B_shape
#print axioms B_L
end AdS5CFT4.Localization.JacobiRank
