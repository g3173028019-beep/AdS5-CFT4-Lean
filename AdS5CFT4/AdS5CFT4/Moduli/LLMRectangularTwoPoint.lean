import AdS5CFT4.Moduli.LLMGinibreQR
import AdS5CFT4.Moduli.LLMComplexSlaterGram
import AdS5CFT4.Moduli.LLMDeterminantState

/-! An absolute normalized two-side half-BPS observable for every N,K.
The 4d free operator is a polynomial in all N² independent complex
gauge entries; the LLM side is a ratio of *N*-particle phase-plane
Slater norms. Gaussian two-point and bulk representation data were
calculated separately. Their equality is neither a general finite-N
interacting OPE theorem nor a derivation of protectedness in coupling. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Moduli.LLM.Flux (detPower detPower_eval rectLabel full_rect_operator)
open MeasureTheory Set Matrix MvPolynomial
open scoped ComplexConjugate BigOperators ENNReal Topology
def observable(N K:ℕ)(x:Fin N×Fin N→ℂ):ℝ:=‖(Matrix.of fun i j↦x (i,j)).det‖^(2*K)
theorem integrand_eq (N K:ℕ)(x:Fin N×Fin N→ℂ):
    conj (eval x (detPower N K))*eval x (detPower N K)=(observable N K x:ℂ):=by
  let A:Matrix (Fin N) (Fin N) ℂ:=Matrix.of fun i j↦x (i,j)
  have h:eval x (detPower N K)=A.det^K:=detPower_eval A
  rw [h,mul_comm,Complex.mul_conj',norm_pow,←Complex.ofReal_pow,←pow_mul];unfold observable;rw [Nat.mul_comm K 2]

theorem full_ginibre(N K:ℕ):
    AdS5CFT4.Protected.Gaussian.inner (detPower N K) (detPower N K)=
      ∏i:Fin N,(((K+i.val).factorial:ℂ)/i.val.factorial):=by
  let q:=fun i:Fin N↦((i.val+K).factorial:ℝ)/i.val.factorial
  have pos(i:Fin N):0≤q i:=by unfold q;positivity
  have good:=AdS5CFT4.Protected.Gaussian.integrable_pair (detPower N K) (detPower N K)
  have ig:Integrable (observable N K) (ensemble (Fin N×Fin N)):=by
    have d:=good.re
    simpa only [integrand_eq,RCLike.re_to_complex,Complex.ofReal_re] using d
  have meas:Measurable (fun x↦ENNReal.ofReal (observable N K x)):=by
    unfold observable;simp only [Matrix.det_apply',Matrix.of_apply];fun_prop
  have E:ENNReal.ofReal (∫x,observable N K x ∂ensemble (Fin N×Fin N))=ENNReal.ofReal (∏i,q i):=by
    rw [ofReal_integral_eq_lintegral_ofReal ig (by filter_upwards with x;exact pow_nonneg (norm_nonneg _) _),
      ←(flat_entries (Fin N) (Fin N)).lintegral_comp meas]
    change dint N K=_
    rw [exact_enn,ENNReal.ofReal_prod_of_nonneg (fun i _↦pos i)]
  have v:(∫x,observable N K x ∂ensemble (Fin N×Fin N))=∏i,q i:=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun x↦pow_nonneg (norm_nonneg _) _)) (Finset.prod_nonneg (fun i _↦pos i))).mp E
  unfold AdS5CFT4.Protected.Gaussian.inner;simp_rw [integrand_eq];rw [integral_complex_ofReal,v]
  simp [q,Nat.add_comm]

theorem rectangle_two_point {N K:ℕ}(a:Coefficients (N*K))
    (rep:(Submodule.Quotient.mk a:Sector N (N*K))=schurBasis N (N*K) (rectLabel N K)):
    pairing N a a=slaterRatio N K:=by
  change AdS5CFT4.Protected.Gaussian.inner (AdS4CFT3.M2ActualProtectedTracePolynomialFeatures.literalOperator (N:=N) a)
    (AdS4CFT3.M2ActualProtectedTracePolynomialFeatures.literalOperator (N:=N) a)=_
  rw [full_rect_operator a rep,full_ginibre,rectangular_slater]
#print axioms full_ginibre
#print axioms rectangle_two_point
end AdS5CFT4.Moduli.LLM.Ginibre
