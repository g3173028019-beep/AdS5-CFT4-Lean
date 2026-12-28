import AdS5CFT4.Localization.DefectQuarticPartial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Actual radial half-line primitives of the projected four-point
All terms are independently integrable on z>0. Their true
improper integrals give the final finite coefficient −3/8;
the full x integration carries the remaining factor π.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticZIntegral
open DefectQuarticPartial

def den(k z:ℝ):ℝ:=1+k*z^2
def r2(k z:ℝ):ℝ:=z/(den k z)^2
def r3(k z:ℝ):ℝ:=z/(den k z)^3
def F2(k z:ℝ):ℝ:= -1/(2*k*den k z)
def F3(k z:ℝ):ℝ:= -1/(4*k*(den k z)^2)

theorem den_pos {k:ℝ}(K:0<k)(z:ℝ):0<den k z:=by unfold den;positivity
theorem den_jet(k z:ℝ):HasDerivAt (den k) (2*k*z) z:=by
  unfold den
  apply ((((hasDerivAt_id z).pow 2).const_mul k).const_add 1).congr_deriv
  simp;ring

theorem F2_jet {k:ℝ}(K:0<k)(z:ℝ):HasDerivAt (F2 k) (r2 k z) z:=by
  unfold F2 r2
  apply ((hasDerivAt_const z (-1:ℝ)).fun_div ((den_jet k z).const_mul (2*k)) (mul_pos (by positivity) (den_pos K z)).ne').congr_deriv
  field_simp [K.ne',(den_pos K z).ne'] <;>ring

theorem F3_jet {k:ℝ}(K:0<k)(z:ℝ):HasDerivAt (F3 k) (r3 k z) z:=by
  unfold F3 r3
  apply ((hasDerivAt_const z (-1:ℝ)).fun_div (((den_jet k z).pow 2).const_mul (4*k)) (mul_ne_zero (by positivity :4*k≠0) (pow_ne_zero 2 (den_pos K z).ne'))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [K.ne',(den_pos K z).ne'] <;>ring

theorem den_top {k:ℝ}(K:0<k):Tendsto (den k) atTop atTop:=by
  unfold den
  simpa [add_comm] using tendsto_atTop_add_const_right _ 1 ((tendsto_pow_atTop (by decide:2≠0)).const_mul_atTop K)

theorem F2_lim {k:ℝ}(K:0<k):Tendsto (F2 k) atTop (𝓝 0):=by
  unfold F2
  exact tendsto_const_nhds.div_atTop ((den_top K).const_mul_atTop (by positivity))

theorem F3_lim {k:ℝ}(K:0<k):Tendsto (F3 k) atTop (𝓝 0):=by
  unfold F3
  exact tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide:2≠0)).comp (den_top K)).const_mul_atTop (by positivity))

theorem r2_L1 {k:ℝ}(K:0<k):IntegrableOn (r2 k) (Ioi (0:ℝ)):=
  integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦F2_jet K z) (fun z Z ↦div_nonneg Z.out.le (pow_nonneg (den_pos K z).le _)) (F2_lim K)
theorem r3_L1 {k:ℝ}(K:0<k):IntegrableOn (r3 k) (Ioi (0:ℝ)):=
  integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦F3_jet K z) (fun z Z ↦div_nonneg Z.out.le (pow_nonneg (den_pos K z).le _)) (F3_lim K)

theorem r2_value {k:ℝ}(K:0<k):(∫z in Ioi (0:ℝ),r2 k z)=1/(2*k):=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ ↦F2_jet K z) (fun z Z ↦div_nonneg Z.out.le (pow_nonneg (den_pos K z).le _)) (F2_lim K)]
  simp [F2,den,div_eq_mul_inv,mul_comm]
theorem r3_value {k:ℝ}(K:0<k):(∫z in Ioi (0:ℝ),r3 k z)=1/(4*k):=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ ↦F3_jet K z) (fun z Z ↦div_nonneg Z.out.le (pow_nonneg (den_pos K z).le _)) (F3_lim K)]
  simp [F3,den,div_eq_mul_inv,mul_comm]

theorem radial_decomposition(z:ℝ):
    radial z= -7*r2 4 z+10*r3 4 z+(1/4)*r2 1 z-r3 1 z:=by
  unfold radial r2 r3 den
  simp only [one_mul]
  have E:z/(4*(z^2+1)^2)=(1/4)*(z/(1+z^2)^2):=by
    have H:0<1+z^2:=by positivity
    rw [add_comm (z^2) 1]
    field_simp [H.ne'] <;>ring
  rw [E]
  ring

theorem actual_radial_integral:(∫z in Ioi (0:ℝ),radial z)= -3/8:=by
  have A:IntegrableOn (fun z ↦ -7*r2 4 z) (Ioi (0:ℝ)):=(r2_L1 (by norm_num:0<(4:ℝ))).const_mul _
  have B:IntegrableOn (fun z ↦10*r3 4 z) (Ioi (0:ℝ)):=(r3_L1 (by norm_num:0<(4:ℝ))).const_mul _
  have C:IntegrableOn (fun z ↦(1/4)*r2 1 z) (Ioi (0:ℝ)):=(r2_L1 (by norm_num:0<(1:ℝ))).const_mul _
  have D:=r3_L1 (by norm_num:0<(1:ℝ))
  have AB:IntegrableOn (fun z ↦ -7*r2 4 z+10*r3 4 z) (Ioi (0:ℝ)):=A.add B
  have ABC:IntegrableOn (fun z ↦ -7*r2 4 z+10*r3 4 z+1/4*r2 1 z) (Ioi (0:ℝ)):=AB.add C
  simp_rw [radial_decomposition]
  rw [integral_sub ABC D,integral_add AB C,integral_add A B,
    integral_const_mul,integral_const_mul,integral_const_mul,
    r2_value (by norm_num:0<(4:ℝ)),r3_value (by norm_num:0<(4:ℝ)),
    r2_value (by norm_num:0<(1:ℝ)),r3_value (by norm_num:0<(1:ℝ))]
  norm_num

#print axioms r2_value
#print axioms r3_value
#print axioms actual_radial_integral
end AdS5CFT4.Localization.DefectQuarticZIntegral
