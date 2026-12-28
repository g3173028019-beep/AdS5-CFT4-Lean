import AdS5CFT4.Gauge.RCurrentOPEReadout
/-! The first variation in the profile direction is an actual
boundary work, not set to zero by fiat. On every finite positive
radial cutoff, the independently checked vacuum Maxwell equation
and ordinary FTC give stationarity for fixed endpoint values.
Removing UV/IR cutoffs for a varying on-shell branch still needs
legitimate source regularity and control at the receding horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentOPE
open Real Filter Set MeasureTheory
open AdS5CFT4.Protected.BoundaryPhoton
open scoped Topology Interval

def profileWork(q:ℝ)(ψ d:ℝ→ℝ)(z:ℝ):ℝ:=
  (slope q z*d z+q^2*profile q z*ψ z)/z
def surfaceWork(q:ℝ)(ψ:ℝ→ℝ)(z:ℝ):ℝ:=ψ z*slope q z/z

theorem true_surface_jet {q z:ℝ}(hq:0<q)(hz:0<z)(ψ d:ℝ→ℝ)
    (D:HasDerivAt ψ (d z) z):
    HasDerivAt (surfaceWork q ψ) (profileWork q ψ d z) z:=by
  have A:acceleration q z=slope q z/z+q^2*profile q z:=by
    linarith [actual_Maxwell_radial hq hz]
  unfold surfaceWork profileWork
  apply ((D.mul (actual_slope_jet hq hz)).fun_div (hasDerivAt_id' z) hz.ne').congr_deriv
  rw [A]
  simp only [id_eq,Pi.mul_apply]
  field_simp [hz.ne'] <;>ring

theorem true_cutoff_profile_work {q a b:ℝ}(hq:0<q)(ha:0<a)(hab:a≤b)
    (ψ d:ℝ→ℝ)(D:∀z∈Icc a b,HasDerivAt ψ (d z) z)(DC:ContinuousOn d (Icc a b)):
    (∫z in a..b,profileWork q ψ d z)=surfaceWork q ψ b-surfaceWork q ψ a:=by
  have C:ContinuousOn ψ (Icc a b):=fun z hz=>(D z hz).continuousAt.continuousWithinAt
  have P:ContinuousOn (profile q) (Icc a b):=fun z hz=>(actual_profile_jet hq (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have S:ContinuousOn (slope q) (Icc a b):=fun z hz=>(actual_slope_jet hq (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have F:ContinuousOn (profileWork q ψ d) (Icc a b):=
    ((S.mul DC).add ((continuous_const.continuousOn.mul P).mul C)).div continuousOn_id
      (fun z hz=>(ha.trans_le hz.1).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun z hz=>by
      have H:z∈Icc a b:=by simpa [uIcc_of_le hab] using hz
      exact true_surface_jet hq (ha.trans_le H.1) ψ d (D z H))
    (F.intervalIntegrable_of_Icc hab)

theorem fixed_source_stationarity {q a b:ℝ}(hq:0<q)(ha:0<a)(hab:a≤b)
    (ψ d:ℝ→ℝ)(D:∀z∈Icc a b,HasDerivAt ψ (d z) z)(DC:ContinuousOn d (Icc a b))
    (fixedA:ψ a=0)(fixedB:ψ b=0):
    (∫z in a..b,profileWork q ψ d z)=0:=by
  rw [true_cutoff_profile_work hq ha hab ψ d D DC]
  simp [surfaceWork,fixedA,fixedB]

/-- Actual local derivative of the phase-paired quadratic density
along an affine normalized-profile perturbation Φ+eψ, with
Φ′+eψ′. Both geometric and profile terms appear. -/
def perturbedDensity(L g q:ℝ)(ψ d:ℝ→ℝ)(e z:ℝ):ℝ:=
  L/(2*g^2)*((1-e*z^4)*(slope q z+e*d z)^2+q^2*(profile q z+e*ψ z)^2)/z

theorem true_affine_tangent {L g q z:ℝ}(hz:0<z)(ψ d:ℝ→ℝ):
    HasDerivAt (fun e=>perturbedDensity L g q ψ d e z)
      (tangentDensity L g q z+L/g^2*profileWork q ψ d z) 0:=by
  have A:=((hasDerivAt_id' (0:ℝ)).mul_const (z^4)).const_sub 1
  have B:=((hasDerivAt_id' (0:ℝ)).mul_const (d z)).const_add (slope q z)
  have C:=((hasDerivAt_id' (0:ℝ)).mul_const (ψ z)).const_add (profile q z)
  apply ((((A.mul (B.pow 2)).add ((C.pow 2).const_mul (q^2))).const_mul (L/(2*g^2))).div_const z).congr_deriv
  unfold tangentDensity transverseWork profileWork
  norm_num
  field_simp [hz.ne'] <;>ring

theorem true_cutoff_tangent {L g q a b:ℝ}(hq:0<q)(ha:0<a)(hab:a≤b)
    (ψ d:ℝ→ℝ)(D:∀z∈Icc a b,HasDerivAt ψ (d z) z)(DC:ContinuousOn d (Icc a b))
    (fixedA:ψ a=0)(fixedB:ψ b=0):
    (∫z in a..b,tangentDensity L g q z+L/g^2*profileWork q ψ d z)=
      ∫z in a..b,tangentDensity L g q z:=by
  have HT:IntervalIntegrable (tangentDensity L g q) volume a b:=by
    have I:IntegrableOn (tangentDensity L g q) (Ioi (0:ℝ)):=(true_tangent_action (L:=L) (g:=g) hq).1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact I.mono_set (fun _ hz=>ha.trans hz.1)
  have C:ContinuousOn ψ (Icc a b):=fun z hz=>(D z hz).continuousAt.continuousWithinAt
  have P:ContinuousOn (profile q) (Icc a b):=fun z hz=>(actual_profile_jet hq (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have S:ContinuousOn (slope q) (Icc a b):=fun z hz=>(actual_slope_jet hq (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have F:ContinuousOn (profileWork q ψ d) (Icc a b):=
    ((S.mul DC).add ((continuous_const.continuousOn.mul P).mul C)).div continuousOn_id
      (fun z hz=>(ha.trans_le hz.1).ne')
  have HW:=F.intervalIntegrable_of_Icc hab (μ:=volume)
  rw [intervalIntegral.integral_add HT (HW.const_mul _),intervalIntegral.integral_const_mul,
    fixed_source_stationarity hq ha hab ψ d D DC fixedA fixedB,mul_zero,add_zero]
#print axioms true_surface_jet
#print axioms fixed_source_stationarity
#print axioms true_affine_tangent
#print axioms true_cutoff_tangent
end AdS5CFT4.Gauge.RCurrentOPE
