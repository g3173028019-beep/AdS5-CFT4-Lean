import AdS5CFT4.Gauge.RNScalarThresholdExtension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Weighted compactness estimates for genuine normalized radial
profiles. The Poincaré endpoints are degenerate, so use the actual
inverse-weight logarithmic primitive, not a uniform positive global
lower bound. These provide local equicontinuity and an integrable
logarithmic pointwise majorant; compact form-domain completion and
weak lower semicontinuity are separate questions. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set MeasureTheory AdS5CFT4.Gauge.RNScalar
open scoped Interval Topology

theorem neutralP_lower {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):x*(1-x)≤neutralP x:=by
  have A:x^4≤x:=by
    have B:x^3≤1:=by simpa using pow_le_pow_left₀ hx.1.le hx.2.le 3
    nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr B)]
  unfold neutralP
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left A _) hx.1.le

theorem neutralP_pos {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):0<neutralP x:=
  (mul_pos hx.1 (sub_pos.mpr hx.2)).trans_le (neutralP_lower hx)

theorem normalized_anchor(t:Trial):
    ∃a∈Icc (1/4:ℝ) (3/4),normalizedY t a ^ 2≤16:=by
  by_contra! N
  let f:=fun x=>x*(normalizedY t x)^2
  have F:Continuous f:=continuous_id.mul ((normalizedY_cont t).pow 2)
  have J: (∫x in (1/4:ℝ)..3/4,(4:ℝ))≤∫x in (1/4:ℝ)..3/4,f x:=by
    apply intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _) (F.intervalIntegrable _ _)
    intro x hx
    have A:=N x hx
    have B:0≤x:=by linarith [hx.1]
    have C:=mul_le_mul_of_nonneg_left A.le B
    change 4≤x*(normalizedY t x)^2
    nlinarith [hx.1,C]
  have M:0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] f:=by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ ?_)
    intro x hx;exact mul_nonneg hx.1.le (sq_nonneg _)
  have B:=intervalIntegral.integral_mono_interval (a:=(1/4:ℝ)) (b:=3/4)
    (by norm_num:0≤(1/4:ℝ)) (by norm_num) (by norm_num:(3/4:ℝ)≤1)
    M (F.intervalIntegrable 0 1)
  have C:(∫x in (1/4:ℝ)..3/4,(4:ℝ))=2:=by rw [intervalIntegral.integral_const];norm_num
  have K:(∫x in (0:ℝ)..1,f x)=1:=normalized_mass t
  linarith [J,B,C,K]

theorem kinetic_segment(t:Trial){a b:ℝ}(a0:0≤a)(ab:a≤b)(b1:b≤1):
    (∫x in a..b,neutralP x*(normalizedD t x)^2)≤kineticRatio t:=by
  have C:Continuous neutralP:=by unfold neutralP;fun_prop
  have F:=C.mul ((normalizedD_cont t).pow 2)
  have W:0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun x=>neutralP x*(normalizedD t x)^2):=by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ ?_)
    intro x hx
    exact mul_nonneg (neutralP_nonneg ⟨hx.1.le,hx.2⟩) (sq_nonneg _)
  have B:=intervalIntegral.integral_mono_interval a0 ab b1 W (F.intervalIntegrable 0 1)
  rwa [normalized_kinetic] at B

theorem actual_increment(t:Trial){a b:ℝ}:
    (∫x in a..b,normalizedD t x)=normalizedY t b-normalizedY t a:=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>normalized_jet t x)
    ((normalizedD_cont t).intervalIntegrable _ _)

def logOdds(x:ℝ):ℝ:=log x-log (1-x)
theorem logOdds_jet {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):
    HasDerivAt logOdds (1/(x*(1-x))) x:=by
  have A:=hasDerivAt_log hx.1.ne'
  have B:HasDerivAt (fun u:ℝ=>1-u) (-1) x:=by simpa using (hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)
  have C:HasDerivAt (fun u:ℝ=>log (1-u)) ((1-x)⁻¹*(-1)) x:=
    (hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x B
  unfold logOdds
  apply (A.fun_sub C).congr_deriv
  field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne'] <;>ring

theorem logOdds_integral {a b:ℝ}(a0:0<a)(ab:a≤b)(b1:b<1):
    (∫x in a..b,1/(x*(1-x)))=logOdds b-logOdds a:=by
  have C:ContinuousOn (fun x:ℝ=>1/(x*(1-x))) (Icc a b):=
    continuousOn_const.div (continuous_id.continuousOn.mul (continuousOn_const.sub continuous_id.continuousOn))
      (fun x hx=>mul_ne_zero (a0.trans_le hx.1).ne' (sub_pos.mpr (hx.2.trans_lt b1)).ne')
  have I:IntervalIntegrable (fun x:ℝ=>1/(x*(1-x))) volume a b:=by
    rw [←uIcc_of_le ab] at C;exact C.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx=>by rw [uIcc_of_le ab] at hx;exact logOdds_jet ⟨a0.trans_le hx.1,hx.2.trans_lt b1⟩) I

#print axioms normalized_anchor
#print axioms logOdds_integral
end AdS5CFT4.Gauge.RNScalar.Threshold
