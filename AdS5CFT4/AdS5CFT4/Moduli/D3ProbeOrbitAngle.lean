import AdS5CFT4.Moduli.D3ProbeOrbitImpact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual inverse-radius turning-angle integral on the positive
scattering branch. At the turning point the original square root
is singular; the sine substitution gives a genuine regular compact
integral as long as the two turning roots are distinct. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real MeasureTheory Set Filter
open scoped Interval Topology

def orbitKappa(d:ℝ):ℝ:=d/(1+d)^2
def orbitU(d θ:ℝ):ℝ:=sqrt (1+d)*sin θ
def angleDen(d θ:ℝ):ℝ:=sqrt (1-d*sin θ^2)
def angleKernel(d θ:ℝ):ℝ:=(angleDen d θ)⁻¹

theorem kappa_range {d:ℝ}(dp:0<d)(d1:d<1):
    0<orbitKappa d ∧ orbitKappa d<1/4:=by
  constructor
  · unfold orbitKappa;positivity
  · unfold orbitKappa
    apply (div_lt_iff₀ (show 0<(1+d)^2 by positivity)).mpr
    nlinarith [sq_pos_of_ne_zero (show 1-d≠0 by linarith)]

theorem factor_inverse_theta {d:ℝ}(dp:0≤d)(θ:ℝ):
    inverseRadiusPoly (orbitKappa d) (orbitU d θ)=(cos θ)^2*(1-d*sin θ^2):=by
  have h:0<1+d:=by positivity
  unfold inverseRadiusPoly orbitKappa orbitU
  rw [mul_pow,mul_pow,sq_sqrt h.le,show sqrt (1+d)^4=(sqrt (1+d)^2)^2 by ring,sq_sqrt h.le]
  field_simp [h.ne']
  rw [show cos θ^2=1-sin θ^2 by linarith [sin_sq_add_cos_sq θ] ]
  ring

theorem angle_den_pos {d:ℝ}(dp:0≤d)(d1:d<1)(θ:ℝ):0<angleDen d θ:=by
  unfold angleDen
  apply sqrt_pos.mpr
  have H:sin θ^2≤1:=by nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
  linarith [mul_le_mul_of_nonneg_left H dp]

theorem orbitU_jet(d θ:ℝ):HasDerivAt (orbitU d) (sqrt (1+d)*cos θ) θ:=
  (Real.hasDerivAt_sin θ).const_mul _

theorem true_cutoff_angle {d θ:ℝ}(dp:0≤d)(d1:d<1)(θp:0≤θ)(θ1:θ<Real.pi/2):
    (∫u in (0:ℝ)..orbitU d θ,(sqrt (inverseRadiusPoly (orbitKappa d) u))⁻¹)=
      sqrt (1+d)*(∫v in (0:ℝ)..θ,angleKernel d v):=by
  have pos:∀v∈uIcc (0:ℝ) θ,0<cos v:=by
    rw [uIcc_of_le θp];intro v hv
    exact cos_pos_of_mem_Ioo ⟨by linarith [hv.1,pi_pos],hv.2.trans_lt θ1⟩
  have P:∀v∈uIcc (0:ℝ) θ,0 < inverseRadiusPoly (orbitKappa d) (orbitU d v):=by
    intro v hv
    rw [factor_inverse_theta dp]
    exact mul_pos (sq_pos_of_pos (pos v hv)) (sqrt_pos.mp (angle_den_pos dp d1 v))
  have cD:Continuous (fun v=>sqrt (1+d)*cos v):=by fun_prop
  have H:ContinuousOn (fun u=>(sqrt (inverseRadiusPoly (orbitKappa d) u))⁻¹)
      (orbitU d '' uIcc (0:ℝ) θ):=by
    intro u hu
    obtain ⟨v,hv,rfl⟩:=hu
    have c:Continuous (fun u=>sqrt (inverseRadiusPoly (orbitKappa d) u)):=by unfold inverseRadiusPoly;fun_prop
    exact (c.continuousAt.inv₀ (sqrt_pos.mpr (P v hv)).ne').continuousWithinAt
  have h:=intervalIntegral.integral_comp_mul_deriv' (f:=orbitU d)
    (fun v _=>orbitU_jet d v) cD.continuousOn H
  rw [show orbitU d 0=0 by simp [orbitU] ] at h
  rw [←h,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  have c:=pos v hv
  have den:=angle_den_pos dp d1 v
  simp only [Function.comp_apply]
  rw [factor_inverse_theta dp,sqrt_mul (sq_nonneg (cos v)),sqrt_sq c.le]
  change ((cos v*angleDen d v)⁻¹)*(sqrt (1+d)*cos v)=sqrt (1+d)*(angleDen d v)⁻¹
  field_simp [c.ne',den.ne'] <;>ring

def halfAngle(d:ℝ):ℝ:=sqrt (1+d)*(∫v in (0:ℝ)..(Real.pi/2),angleKernel d v)
def deflection(d:ℝ):ℝ:=2*halfAngle d-Real.pi

theorem actual_outer_angle_limit {d:ℝ}(dp:0≤d)(d1:d<1):
    Tendsto (fun θ=>∫u in (0:ℝ)..orbitU d θ,(sqrt (inverseRadiusPoly (orbitKappa d) u))⁻¹)
      (𝓝[<] (Real.pi/2)) (𝓝 (halfAngle d)):=by
  have c:Continuous (angleKernel d):=by
    apply Continuous.inv₀
    · fun_prop
    · intro v;exact (angle_den_pos dp d1 v).ne'
  have C:Continuous (fun θ:ℝ=>sqrt (1+d)*(∫v in (0:ℝ)..θ,angleKernel d v)):=
    continuous_const.mul (intervalIntegral.continuous_primitive (fun a b=>c.intervalIntegrable a b) 0)
  apply ((C.continuousAt (x:=Real.pi/2)).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<Real.pi/2 by positivity)] with θ h
  exact (true_cutoff_angle dp d1 h.1.le h.2).symm
#print axioms true_cutoff_angle
#print axioms actual_outer_angle_limit
end AdS5CFT4.Moduli.ProbeOrbit
