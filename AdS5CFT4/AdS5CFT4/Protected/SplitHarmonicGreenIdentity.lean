import AdS5CFT4.Protected.SplitHarmonicAngularCalc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! True angular total-derivative identity for the H₅
principal-series harmonic. The weighted radial KG residual
is the actual t derivative of a boundary flux vanishing at
both poles t=±1. This proves the harmonic equation without
assuming a special-function Green identity. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Set MeasureTheory Filter
open scoped Topology

def polarFlux(ν u t:ℝ):ℂ:=
  plus ν/(Real.sinh u:ℂ)*((1-t^2:ℝ):ℂ)^2*angular ν u t/(D u t:ℂ)
def polarDerivative(ν u t:ℝ):ℂ:=
  -(4*plus ν*(t:ℂ)*((1-t^2:ℝ):ℂ)*angular ν u t)/((Real.sinh u:ℂ)*(D u t:ℂ))-
  plus ν*(plus ν+1)*((1-t^2:ℝ):ℂ)^2*angular ν u t/(D u t:ℂ)^2
lemma sinh_ne(u:ℝ)(hu:0<u):(Real.sinh u:ℂ)≠0:=by exact_mod_cast (Real.sinh_pos_iff.mpr hu).ne'
lemma D_ne(u t:ℝ)(ht:‖t‖≤1):(D u t:ℂ)≠0:=by exact_mod_cast (D_pos u t ht).ne'
lemma polarFlux_jet(ν u t:ℝ)(hu:0<u)(ht:‖t‖≤1):
    HasDerivAt (polarFlux ν u) (polarDerivative ν u t) t:=by
  have A:HasDerivAt (fun t:ℝ=>1-t^2) (-2*t) t:=by
    convert (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_pow 2 t) using 1 <;> first | rfl | (ext y;rfl) | simp
  have C:=((A.ofReal_comp.pow 2).const_mul (plus ν/(Real.sinh u:ℂ))).mul (angular_t_deriv ν u t ht)
  have H:=C.div (D_tjet u t).ofReal_comp (D_ne u t ht)
  convert H using 1
  · rfl
  · unfold polarDerivative
    simp only [Pi.mul_apply,Pi.pow_apply,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_div,
      Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one]
    field_simp [D_ne u t ht,sinh_ne u hu]
    ring
theorem weighted_green_identity(ν u t:ℝ)(hu:0<u)(ht:‖t‖≤1):
    F2 ν u t+4*(Real.cosh u:ℂ)/(Real.sinh u:ℂ)*F1 ν u t-
        plus ν*(plus ν-4)*F0 ν u t=polarDerivative ν u t:=by
  have Z:(D u t:ℂ)≠0:=D_ne u t ht
  have S:(Real.sinh u:ℂ)≠0:=sinh_ne u hu
  have E:((B u t:ℂ)^2-(D u t:ℂ)^2)= -((1-t^2:ℝ):ℂ):=by
    exact_mod_cast (show B u t^2-D u t^2=-(1-t^2) by linarith [Bsq u t])
  have H:(Real.sinh u:ℂ)*(D u t:ℂ)-(Real.cosh u:ℂ)*(B u t:ℂ)=-(t:ℂ):=by exact_mod_cast crossHyp u t
  unfold F2 F1 F0 angularWeight angSecond angPrime ratio
  simp only [Complex.ofReal_div]
  calc
    _=((1-t^2:ℝ):ℂ)*angular ν u t*
      (plus ν*(plus ν+1)*((B u t:ℂ)^2-(D u t:ℂ)^2)/(D u t:ℂ)^2+
        4*plus ν*((Real.sinh u:ℂ)*(D u t:ℂ)-(Real.cosh u:ℂ)*(B u t:ℂ))/
          ((Real.sinh u:ℂ)*(D u t:ℂ))):=by
      field_simp [Z,S];ring
    _=_:=by rw [E,H];unfold polarDerivative;ring
lemma polar_derivative_cont(ν u:ℝ)(hu:0<u):
    ContinuousOn (polarDerivative ν u) (Icc (-1) 1):=by
  have A:ContinuousOn (angular ν u) (Icc (-1) 1):=fun t ht=>
    (angular_t_deriv ν u t (tnorm t ht)).continuousAt.continuousWithinAt
  have C:Continuous (fun t:ℝ=>(D u t:ℂ)):=by unfold D;fun_prop
  have P:Continuous (fun t:ℝ=>((1-t^2:ℝ):ℂ)):=by fun_prop
  unfold polarDerivative
  exact ((((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul P.continuousOn).mul A).neg.div
      (continuousOn_const.mul C.continuousOn) (fun t ht=>mul_ne_zero (sinh_ne u hu) (D_ne u t (tnorm t ht)))).sub
    ((((continuousOn_const.mul (P.pow 2).continuousOn).mul A)).div ((C.pow 2).continuousOn)
      (fun t ht=>pow_ne_zero _ (D_ne u t (tnorm t ht))))
theorem true_polar_boundary_cancel(ν u:ℝ)(hu:0<u):
    (∫t,polarDerivative ν u t ∂angleMeasure)=0:=by
  have C:ContinuousOn (polarDerivative ν u) (uIcc (-1) 1):=by
    rw [uIcc_of_le (by norm_num: (-1:ℝ)≤1)]
    exact polar_derivative_cont ν u hu
  unfold angleMeasure
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>polarFlux_jet ν u t hu (tnorm t (by simpa [uIcc_of_le (by norm_num: (-1:ℝ)≤1)] using ht))) C.intervalIntegrable]
  simp [polarFlux]
lemma mean_L1_0(ν u:ℝ):Integrable (F0 ν u) angleMeasure:=compact_angle_L1 (F0 ν) u (F0_cont ν u) (F0_meas ν u)
lemma mean_L1_1(ν u:ℝ):Integrable (F1 ν u) angleMeasure:=compact_angle_L1 (F1 ν) u (F1_cont ν u) (F1_meas ν u)
lemma mean_L1_2(ν u:ℝ):Integrable (F2 ν u) angleMeasure:=compact_angle_L1 (F2 ν) u (F2_cont ν u) (F2_meas ν u)
theorem actual_mean_harmonic(ν u:ℝ)(hu:0<u):
    mean2 ν u+4*(Real.cosh u:ℂ)/(Real.sinh u:ℂ)*mean1 ν u-
      plus ν*(plus ν-4)*mean0 ν u=0:=by
  unfold mean0 mean1 mean2
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (mean_L1_2 ν u) ((mean_L1_1 ν u).const_mul _)]
  have J:=integral_sub ((mean_L1_2 ν u).add ((mean_L1_1 ν u).const_mul (4*(Real.cosh u:ℂ)/(Real.sinh u:ℂ))))
    ((mean_L1_0 ν u).const_mul (plus ν*(plus ν-4)))
  change (∫t,F2 ν u t+4*(Real.cosh u:ℂ)/(Real.sinh u:ℂ)*F1 ν u t-plus ν*(plus ν-4)*F0 ν u t ∂angleMeasure)=_ at J
  simp only [Pi.add_apply] at J
  rw [←J]
  have E:(∫t,F2 ν u t+4*(Real.cosh u:ℂ)/(Real.sinh u:ℂ)*F1 ν u t-
      plus ν*(plus ν-4)*F0 ν u t ∂angleMeasure)=∫t,polarDerivative ν u t ∂angleMeasure:=by
    apply integral_congr_ae
    filter_upwards [angle_AE] with t ht
    exact weighted_green_identity ν u t hu (tnorm t ⟨ht.1.le,ht.2.le⟩)
  rw [E,true_polar_boundary_cancel ν u hu]
lemma principal_mass(ν:ℝ):plus ν*(plus ν-4)=-(4+(ν:ℂ)^2):=by
  unfold plus
  linear_combination ((ν:ℂ)^2)*Complex.I_mul_I
lemma zonal_jet(ν u:ℝ):HasDerivAt (zonal ν) ((3/4:ℂ)*mean1 ν u) u:=by
  exact (mean_prime ν u).const_mul _
lemma zonal_second_jet(ν u:ℝ):
    deriv (deriv (zonal ν)) u=(3/4:ℂ)*mean2 ν u:=by
  have E:deriv (zonal ν)=fun x=>(3/4:ℂ)*mean1 ν x:=funext fun x=>(zonal_jet ν x).deriv
  rw [E,((mean_second ν u).const_mul (3/4:ℂ)).deriv]
theorem actual_principal_harmonic(ν u:ℝ)(hu:0<u):
    deriv (deriv (zonal ν)) u+4*(Real.cosh u:ℂ)/(Real.sinh u:ℂ)*deriv (zonal ν) u+
      (4+(ν:ℂ)^2)*zonal ν u=0:=by
  rw [zonal_second_jet,(zonal_jet ν u).deriv]
  have H:=actual_mean_harmonic ν u hu
  rw [principal_mass] at H
  change (3/4:ℂ)*mean2 ν u+4*(Real.cosh u:ℂ)/(Real.sinh u:ℂ)*((3/4:ℂ)*mean1 ν u)+
    (4+(ν:ℂ)^2)*((3/4:ℂ)*mean0 ν u)=0
  linear_combination (3/4:ℂ)*H
#print axioms polarFlux_jet
#print axioms true_polar_boundary_cancel
#print axioms actual_principal_harmonic
end AdS5CFT4.Protected.SplitH
