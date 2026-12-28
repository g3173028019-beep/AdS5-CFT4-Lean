import AdS5CFT4.Gauge.VectorSourceRegularity

/-! # Actual analytic germs of all four source/response matching coefficients

Although x log x is not differentiable at x=0, it is a fixed continuous
radial vector. The source subtraction is polynomial in frequency valued
in the uniform Banach space. Thus neither the log anomaly nor the horizon
creates an unproved frequency-regularity hypothesis. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Real Set Filter VectorShear
open ShearVolterra (Seg)
open scoped Topology ContDiff
private instance : IsBoundedSMul ℝ Cend := IsBoundedSMul.of_norm_smul_le
  (fun l f=>ContinuousLinearMap.opNorm_smul_le l f)

private def xM (n : ℕ) : S := ⟨fun x=>(x:ℝ)^n,continuous_subtypeVal.pow n⟩
private def xLog : S := ⟨fun x=>(x:ℝ)*log x,Real.continuous_mul_log.comp continuous_subtypeVal⟩
private def logM (n : ℕ) : S := xLog*xM n

private theorem poly_jet (l p : ℝ) : sourceR l p=(rem0 l p)•(1:S)+
    (-5*a l+2*l*e l p+p*d l)•xM 1+(6*b l p)•xM 2+(8*c l p+7*d l)•xM 3+
    (10*e l p)•xM 4+(p*c l p+7*l*e l p)•logM 0+(p*e l p)•logM 1+
    (7*c l p)•logM 2+(16*e l p)•logM 3 := by
  ext x;simp [sourceR,remainder,rem0,xM,logM,xLog];ring

private theorem jet_analytic (p l : ℝ) : ContDiffAt ℝ ω (fun t=>sourceR t p) l := by
  simp_rw [poly_jet];unfold rem0 a c d e b;fun_prop
private theorem ianalytic (p l : ℝ) (g : inverseGood l p) : ContDiffAt ℝ ω (fun t=>coulomb t p) l := by
  let W := Units.oneSub (LOp l p) g
  have A : ContDiffAt ℝ ω (@Ring.inverse Cend _) (1-LOp l p) := (analyticAt_inverse (𝕜:=ℝ) W).contDiffAt
  apply A.comp l
  exact contDiffAt_const.sub ((contDiffAt_id.smul (contDiffAt_const (c:=Uop))).add contDiffAt_const)

/-- These coefficients are derived on the real radial problem; their germs
are analytic, not merely differentiable real-axis fits. -/
theorem analytic_coeffs {l p : ℝ} (g : inverseGood l p) :
    AnalyticAt ℝ (fun t=>hA t p) l ∧ AnalyticAt ℝ (fun t=>hB t p) l ∧
    AnalyticAt ℝ (fun t=>outA t p) l ∧ AnalyticAt ℝ (fun t=>outB t p) l := by
  have u : ContDiffAt ℝ ω (fun t=>ut t p) l := (ianalytic p l g).clm_apply contDiffAt_const
  have f := jet_analytic p l
  have v : ContDiffAt ℝ ω (fun t=>vt t p) l := (ianalytic p l g).clm_apply (Ktwo.contDiff.contDiffAt.comp l f)
  refine ⟨ContDiffAt.analyticAt ?_,ContDiffAt.analyticAt ?_,ContDiffAt.analyticAt ?_,ContDiffAt.analyticAt ?_⟩
  · unfold hA qReg;fun_prop (disch:=assumption)
  · unfold hB qReg;fun_prop (disch:=assumption)
  · change ContDiffAt ℝ ω (fun t=>(ContinuousMap.evalCLM ℝ zero) ((1:ℝ)•(1:S)+T (ut t p))) l
    fun_prop (disch:=assumption)
  · change ContDiffAt ℝ ω (fun t=>(ContinuousMap.evalCLM ℝ zero) ((0:ℝ)•(1:S)+T (vt t p))) l
    fun_prop (disch:=assumption)

#print axioms analytic_coeffs
end AdS5CFT4.Gauge.VectorSource
