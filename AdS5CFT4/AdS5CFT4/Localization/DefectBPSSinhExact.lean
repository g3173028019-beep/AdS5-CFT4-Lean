import AdS5CFT4.Localization.DefectBPSMixedMoment
import AdS5CFT4.Localization.WilsonSignedBessel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
/-! Exact finite-coupling moments of the original planar defect
topological sinh measure. Use the actual nonnegative sinh Taylor
polynomials, the true compact support envelope, and the independently
computed square-root moments. This is not a strong-coupling saddle. -/
noncomputable section
open Real MeasureTheory Finset Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectBPS
open DefectTopFunctional DefectTopMoment DefectTopSaddle WilsonZeros

def sinhTerm(L:ℝ)(p k:ℕ)(y:ℝ):ℝ:=y^(2*p)*(L*base y)^(2*k+1)/(2*k+1).factorial

def sinhPartial(L:ℝ)(p n:ℕ)(y:ℝ):ℝ:=∑k∈range n,sinhTerm L p k y

lemma sinh_term_eq(L:ℝ)(p k:ℕ)(y:ℝ):
    sinhTerm L p k y=(L^(2*k+1)/(2*k+1).factorial)*(y^(2*p)*base y^(2*k+1)):=by
  unfold sinhTerm
  rw [mul_pow]
  ring

lemma sinh_term_integrable(L:ℝ)(p k:ℕ):Integrable (sinhTerm L p k):=by
  rw [show sinhTerm L p k=(fun y=>(L^(2*k+1)/(2*k+1).factorial)*(y^(2*p)*base y^(2*k+1))) from funext (sinh_term_eq L p k)]
  exact (M_int p k).const_mul _

lemma sinh_full_sum(L:ℝ)(p:ℕ)(y:ℝ):
    HasSum (fun k=>sinhTerm L p k y) (y^(2*p)*weight L y):=by
  have H:HasSum (fun k:ℕ=>(L*base y)^(2*k+1)/(2*k+1).factorial) (sinh (L*base y)):=Real.hasSum_sinh _
  convert H.mul_left (y^(2*p)) using 1
  · funext k
    unfold sinhTerm
    ring
  · rfl

lemma sinh_partial_bound{L:ℝ}(A:0≤L)(p n:ℕ)(y:ℝ):
    0 ≤ sinhPartial L p n y ∧ sinhPartial L p n y≤y^(2*p)*weight L y:=by
  have P(k:ℕ):0 ≤ sinhTerm L p k y:=by
    unfold sinhTerm
    have N:0≤base y:=(base_bounds y).1
    rw [pow_mul y]
    positivity
  refine ⟨sum_nonneg (fun k _=>P k),?_⟩
  have H:=sinh_full_sum L p y
  have E:=H.summable.sum_le_tsum (range n) (fun k _=>P k)
  rwa [H.tsum_eq] at E

theorem sinh_measured_limit{L:ℝ}(A:0≤L)(p:ℕ):
    Tendsto (fun n:ℕ=>∫y,sinhPartial L p n y) atTop (𝓝 (J L (2*p))):=by
  apply tendsto_integral_filter_of_dominated_convergence
    (bound:=fun y=>y^(2*p)*weight L y)
  · exact Eventually.of_forall (fun n=>(integrable_finsetSum _ (fun k _=>sinh_term_integrable L p k)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun n=>Eventually.of_forall (fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sinh_partial_bound A p n y).1]
      exact (sinh_partial_bound A p n y).2))
  · exact actual_L1 L (by fun_prop)
  · exact Eventually.of_forall (fun y=>(sinh_full_sum L p y).tendsto_sum_nat)

def mscale(L:ℝ)(p:ℕ):ℝ:=π*((2*p).factorial:ℝ)*L/(2*4^p*(p.factorial:ℝ))
def u(L:ℝ):ℝ:=L^2/4

theorem integrated_term(L:ℝ)(p k:ℕ):
    (∫y,sinhTerm L p k y)=mscale L p*shiftTerm (p+1) k (u L):=by
  simp_rw [sinh_term_eq,integral_const_mul]
  change (L^(2*k+1)/(2*k+1).factorial)*M p k=_
  rw [M_exact]
  unfold Mform mscale shiftTerm u
  rw [Nat.factorial_succ (2*k+1),Nat.factorial_succ k,show p+k+1=k+(p+1) by omega]
  -- all factorials are strictly positive; separate the exact even powers
  rw [show k+(p+1)=k+p+1 by omega]
  simp only [pow_succ L (2*k),pow_mul L 2,div_pow,pow_succ (4:ℝ) (k+p),pow_add (4:ℝ) k p]
  push_cast
  field_simp (disch:=positivity)
  <;>ring

theorem J_exact{L:ℝ}(A:0≤L)(p:ℕ):
    J L (2*p)=mscale L p*shiftBessel (p+1) (u L):=by
  have T:=sinh_measured_limit A p
  have F:∀n:ℕ,(∫y,sinhPartial L p n y)=mscale L p*∑k∈range n,shiftTerm (p+1) k (u L):=by
    intro n
    unfold sinhPartial
    rw [integral_finsetSum _ (fun k _=>sinh_term_integrable L p k)]
    simp_rw [integrated_term,←mul_sum]
  simp_rw [F] at T
  have S:=((shift_summable (p+1) (u L)).hasSum.tendsto_sum_nat).const_mul (mscale L p)
  exact tendsto_nhds_unique T S

#print axioms integrated_term
#print axioms J_exact
end AdS5CFT4.Localization.DefectBPS
