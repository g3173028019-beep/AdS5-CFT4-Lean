import AdS5CFT4.Moduli.D3ShellPolarRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! True polar angular disintegration on S5 for arbitrary nonnegative
functions of the component along any unit vector. The fifth-power radial
Jacobian comes from the earlier spectator integral and the actual
two-dimensional polar map. No use of a harmonic mean theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell
open MeasureTheory Set Filter Metric Real
open scoped ENNReal

def radialWeight(r:ℝ):ℝ≥0∞:=if r<1 then ENNReal.ofReal (r^5) else 0
def angularWeight(f:ℝ→ℝ≥0∞)(θ:ℝ):ℝ≥0∞:=
    if 0<θ then ENNReal.ofReal (Real.sin θ^4)*f (Real.cos θ) else 0
def angularMoment(f:ℝ→ℝ≥0∞):ℝ≥0∞:=
    ∫⁻θ in Ioo (0:ℝ) π,ENNReal.ofReal (Real.sin θ^4)*f (Real.cos θ)

private theorem radialWeight_meas:Measurable radialWeight:=by
  unfold radialWeight
  exact ((measurable_id.pow_const 5).ennreal_ofReal).piecewise (measurableSet_lt measurable_id (measurable_const (a:=(1:ℝ)))) measurable_const
private theorem angularWeight_meas {f:ℝ→ℝ≥0∞}(fm:Measurable f):Measurable (angularWeight f):=by
  unfold angularWeight
  have M:Measurable (fun θ:ℝ=>ENNReal.ofReal (sin θ^4)*f (cos θ)):=
    ((continuous_sin.measurable.pow_const 4).ennreal_ofReal).mul (fm.comp continuous_cos.measurable)
  exact M.piecewise (measurableSet_Ioi (a:=(0:ℝ))) measurable_const

private theorem radialWeight_mass:
    (∫⁻r in Ioi (0:ℝ),radialWeight r)=ENNReal.ofReal (1/6):=by
  have E:radialWeight=(Iio (1:ℝ)).indicator (fun r=>ENNReal.ofReal (r^5)):=by ext r;by_cases h:r<1<;>simp [radialWeight,h]
  rw [E,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show Iio (1:ℝ)∩Ioi 0=Ioo 0 1 by ext r;simp [and_comm]]
  have hi:IntegrableOn (fun r:ℝ=>r^5) (Ioo 0 1):=
    ((continuous_id.pow 5).intervalIntegrable 0 1).1.mono_set Ioo_subset_Ioc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr=>pow_nonneg hr.1.le _)),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ)),integral_pow]
  norm_num

private theorem angularWeight_eq_moment(f:ℝ→ℝ≥0∞):
    (∫⁻θ in Ioo (-π) π,angularWeight f θ)=angularMoment f:=by
  have E:angularWeight f=(Ioi (0:ℝ)).indicator (fun θ=>ENNReal.ofReal (sin θ^4)*f (cos θ)):=by
    ext θ;by_cases h:0<θ<;>simp [angularWeight,h]
  rw [E,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have H:Ioi (0:ℝ)∩Ioo (-π) π=Ioo 0 π:=by
    ext θ; simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨a,b,c⟩;exact ⟨a,c⟩
    · rintro ⟨a,b⟩;exact ⟨a,by linarith [Real.pi_pos],b⟩
  rw [H];rfl

private theorem polar_product(f:ℝ→ℝ≥0∞)(r θ:ℝ)(rp:0<r)(th:θ∈Ioo (-π) π):
    ENNReal.ofReal r • radialKernel f (polarCoord.symm (r,θ))=radialWeight r*angularWeight f θ:=by
  change ENNReal.ofReal r * radialKernel f (r*cos θ,r*sin θ)=_
  unfold radialKernel flatKernel radialWeight angularWeight
  have N:(Real.sqrt ((r*cos θ)^2+(r*sin θ)^2))=r:=by
    rw [show (r*cos θ)^2+(r*sin θ)^2=r^2 by nlinarith [congrArg (fun x=>r^2*x) (sin_sq_add_cos_sq θ)],
      Real.sqrt_sq rp.le]
  rw [N,mul_div_cancel_left₀ (cos θ) rp.ne']
  by_cases hp:0<θ
  · have sp:0<sin θ:=sin_pos_of_pos_of_lt_pi hp th.2
    rw [if_pos (mul_pos rp sp),if_pos hp]
    by_cases hr:r<1
    · rw [if_pos hr,if_pos hr]
      change ENNReal.ofReal r*(ENNReal.ofReal ((r*sin θ)^4)*f (cos θ))=
        ENNReal.ofReal (r^5)*(ENNReal.ofReal (sin θ^4)*f (cos θ))
      rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul rp.le,←ENNReal.ofReal_mul (pow_nonneg rp.le 5),
        show r*(r*sin θ)^4=r^5*sin θ^4 by ring]
    · simp [hr]
  · have sp:sin θ≤0:=sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt hp) th.1.le
    have H:¬0<r*sin θ:=not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos rp.le sp)
    simp [H,hp]

theorem plane_angular_measure(f:ℝ→ℝ≥0∞)(fm:Measurable f):
    (∫⁻p:ℝ×ℝ,radialKernel f p)=ENNReal.ofReal (1/6)*angularMoment f:=by
  rw [←lintegral_comp_polarCoord_symm]
  have E:(∫⁻p in polarCoord.target,ENNReal.ofReal p.1 • radialKernel f (polarCoord.symm p))=
      ∫⁻p in polarCoord.target,radialWeight p.1*angularWeight f p.2:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    exact polar_product f p.1 p.2 hp.1 hp.2
  rw [E,show polarCoord.target=Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl]
  change (∫⁻p:ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-π) π,radialWeight p.1*angularWeight f p.2
    ∂(volume:Measure ℝ).prod (volume:Measure ℝ))=_
  rw [←Measure.prod_restrict,lintegral_prod_mul radialWeight_meas.aemeasurable (angularWeight_meas fm).aemeasurable,
    radialWeight_mass,angularWeight_eq_moment]

theorem actual_sphere_angular_measure(u:D3Transverse)(un:‖u‖=1)(f:ℝ→ℝ≥0∞)(fm:Measurable f):
    (∫⁻ω:FiveSphere,f (inner ℝ u ω.val) ∂sphereMeasure)=area5*angularMoment f:=by
  have J:=sphere_ball_direction (innerSL ℝ e0) f fm
  rw [direction_ball_to_plane f fm,plane_angular_measure f fm] at J
  rw [sphere_direction_rotation u un f fm]
  have P(ω:FiveSphere):(innerSL ℝ e0) ω.val=ω.val 0:=by simp [e0,EuclideanSpace.inner_single_left]
  simp_rw [P] at J
  have J':(∫⁻ω:FiveSphere,f (ω.val 0) ∂sphereMeasure)*ENNReal.ofReal (1/6)=
      (area5*angularMoment f)*ENNReal.ofReal (1/6):=by rw [←J];ac_rfl
  exact (ENNReal.mul_left_inj (by norm_num:ENNReal.ofReal (1/6:ℝ)≠0) ENNReal.ofReal_ne_top).mp J'

#print axioms plane_angular_measure
#print axioms actual_sphere_angular_measure
end AdS5CFT4.Moduli.Multi.Shell
