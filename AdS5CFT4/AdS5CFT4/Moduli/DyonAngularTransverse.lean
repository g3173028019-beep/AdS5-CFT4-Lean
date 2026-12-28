import AdS5CFT4.Moduli.DyonAngularFeynman
import AdS5CFT4.Moduli.DyonAngularPhysicalField
import AdS5CFT4.Protected.ShadowRieszConvolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! The other two physical components of the angular momentum
are absolutely integrable. Their vanishing comes from a genuine
Lebesgue-measure-preserving half-turn about the source axis,
not a prescription for conditionally convergent integrals. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonAngular
open Real MeasureTheory
open AdS5CFT4.Protected.Shadow

theorem rpow_radius_inv (r:ℝ)(h:0≤r):
    (r^2)^(-(3/2:ℝ))=(r^3)⁻¹:=by
  rw [←rpow_two,←rpow_mul h,show (2:ℝ)*(-(3/2:ℝ))= -3 by norm_num,rpow_neg h]
  norm_num

theorem pair_readout(d:ℝ)(x:V):pair d x=rho x/denominator d x:=by
  unfold pair denominator
  rw [dist_zero_right,dist_eq_norm x (axis d),rpow_radius_inv _ (norm_nonneg _),
    rpow_radius_inv _ (norm_nonneg _)]
  change rho x * ((‖x‖^3)⁻¹ * (‖x-axis d‖^3)⁻¹)=rho x/(‖x‖^3*‖x-axis d‖^3)
  rw [div_eq_mul_inv,mul_inv]

def crossMoment(d:ℝ)(i:I)(x:V):ℝ:=x i*x 2/denominator d x

theorem transverse_L1 {d:ℝ}(dp:0<d)(i:I)(hi:i≠2):
    Integrable (crossMoment d i):=by
  have nz:(0:V)≠axis d:=dist_pos.mp (by rw [axial_distance dp.le];exact dp)
  have L:=pairRiesz_L1 (n:=3) 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (0:V) (axis d) nz
  apply L.mono'
  · unfold crossMoment denominator
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [volume.ae_ne (0:V),volume.ae_ne (axis d)] with x hx hy
    have x0:0<‖x‖:=norm_pos_iff.mpr hx
    have xd:0<‖x-axis d‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hA:|x i|≤‖x-axis d‖:=by
      have H:=PiLp.norm_apply_le (x-axis d) i
      have h:axis d i=0:=by fin_cases i <;> simp_all [axis]
      simpa [PiLp.sub_apply,h,Real.norm_eq_abs] using H
    have hB:|x 2|≤‖x‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (2:I)
    have C:=mul_le_mul hA hB (abs_nonneg _) xd.le
    rw [Real.norm_eq_abs, crossMoment,abs_div,abs_mul]
    change |x i| * |x 2| / |‖x‖^3*‖x-axis d‖^3| ≤ _
    rw [abs_of_pos (by positivity:0<‖x‖^3*‖x-axis d‖^3)]
    calc
      _≤(‖x-axis d‖*‖x‖)/(‖x‖^3*‖x-axis d‖^3):=div_le_div_of_nonneg_right C (by positivity)
      _=pairRiesz 1 1 0 (axis d) x:=by
        unfold pairRiesz riesz
        rw [dist_zero_right,dist_eq_norm x (axis d)]
        simp only [rpow_neg_one]
        field_simp [x0.ne',xd.ne']

def halfTurn:V ≃ₗᵢ[ℝ] V where
  toFun x:=WithLp.toLp 2 ![-x 0,-x 1,x 2]
  invFun x:=WithLp.toLp 2 ![-x 0,-x 1,x 2]
  left_inv x:=by ext i;fin_cases i <;> simp
  right_inv x:=by ext i;fin_cases i <;> simp
  map_add' x y:=by ext i;fin_cases i <;> simp [PiLp.add_apply,add_comm]
  map_smul' c x:=by ext i;fin_cases i <;> simp [PiLp.smul_apply,smul_eq_mul]
  norm_map' x:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]

theorem halfTurn_axis (d:ℝ):halfTurn (axis d)=axis d:=by
  ext i;fin_cases i <;> simp [halfTurn,axis]

theorem transverse_odd(d:ℝ)(i:I)(hi:i≠2)(x:V):
    crossMoment d i (halfTurn x)= -crossMoment d i x:=by
  have A:‖halfTurn x-axis d‖=‖x-axis d‖:=by
    calc
      _=‖halfTurn x-halfTurn (axis d)‖:=by rw [halfTurn_axis]
      _=_:=by rw [←map_sub,LinearIsometryEquiv.norm_map]
  have B:halfTurn x i= -x i:=by fin_cases i <;> simp_all [halfTurn]
  have C:halfTurn x 2=x 2:=rfl
  unfold crossMoment denominator
  change halfTurn x i * halfTurn x 2/(‖halfTurn x‖^3*‖halfTurn x-axis d‖^3)=_
  rw [B,C,LinearIsometryEquiv.norm_map,A,neg_mul,neg_div]
  rfl

theorem transverse_integral(d:ℝ)(i:I)(hi:i≠2):
    (∫x:V,crossMoment d i x)=0:=by
  have J:=halfTurn.measurePreserving.integral_comp' (f:=halfTurn.toMeasurableEquiv) (crossMoment d i)
  change (∫x:V,crossMoment d i (halfTurn x))=(∫x:V,crossMoment d i x) at J
  simp_rw [transverse_odd d i hi,integral_neg] at J
  linarith

#print axioms transverse_L1
#print axioms transverse_integral
end AdS5CFT4.Moduli.DyonAngular
