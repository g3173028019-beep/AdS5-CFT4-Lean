import AdS5CFT4.Moduli.D3BlackDecouplingGaugeJet
/-! Independent horizon check of the finite-temperature
first metric pullback. The full original Hawking temperature
and true eight-dimensional area have the same first e=α′²
jets as the shifted black family and the constant time
normalization found from the exterior metric components.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real
def tempE(lam uH e:ℝ):ℝ:=uH/(π*sqrt lam)*exp (-2*deformU lam uH uH e)
def areaE5(lam uH e:ℝ):ℝ:=(uH/throatL lam)^3*exp (2*deformU lam uH uH e)
def pulledTemperature(lam uH e:ℝ):ℝ:=
    Black.hawkingT (throatL lam) (chartH lam uH e)*chartTime lam uH e
def pulledArea(lam uH e:ℝ):ℝ:=(chartH lam uH e/throatL lam)^3
theorem actual_tempE {lam uH a:ℝ}(lp:0<lam)(hp:0<uH)(ap:0<a):
    hawkingT (physicalC lam uH a) (physicalH uH a)=tempE lam uH (a^2):=by
  rw [actual_temperature_scaled lp hp ap,actual_W_breathing lp ap]
  unfold tempE
  rw [show -2*deformU lam uH uH (a^2)= -(2*deformU lam uH uH (a^2)) by ring,exp_neg]
  ring
theorem original_area_reduction {lam uH a:ℝ}(lp:0<lam)(hp:0<uH)(ap:0<a):
    horizonArea (physicalC lam uH a) (physicalH uH a)/(a^4*(π^3*(throatL lam)^5))=
      areaE5 lam uH (a^2):=by
  have h:0<physicalH uH a:=by unfold physicalH;positivity
  rw [actual_horizon_area (physicalC_pos lp ap uH) h]
  unfold physicalH
  rw [actual_scaled_warp lp hp ap uH,actual_W_breathing lp ap]
  unfold areaE5
  have l:0<throatL lam:=by unfold throatL;positivity
  have L:sqrt lam=(throatL lam)^2:=by unfold throatL;rw [sq_sqrt (sqrt_nonneg _)]
  rw [L]
  field_simp [ap.ne',hp.ne',pi_pos.ne',l.ne'] <;>ring
theorem actual_tempE_jet {lam uH:ℝ}(lp:0<lam)(hp:0<uH):
    HasDerivAt (tempE lam uH) (-(uH^4/(4*lam))*(uH/(π*sqrt lam))) 0:=by
  unfold tempE
  apply ((((true_deformU_jet lp uH uH).const_mul (-2)).exp).const_mul (uH/(π*sqrt lam))).congr_deriv
  rw [deformU_at_zero lp uH uH,mul_zero,exp_zero]
  unfold leadingU
  ring
theorem pulled_temp_jet {lam uH:ℝ}(lp:0<lam)(hp:0<uH):
    HasDerivAt (pulledTemperature lam uH) (-(uH^4/(4*lam))*(uH/(π*sqrt lam))) 0:=by
  unfold pulledTemperature Black.hawkingT
  rw [show (throatL lam)^2=sqrt lam by unfold throatL;rw [sq_sqrt (sqrt_nonneg _)]]
  apply (((H_e_jet lam uH).div_const (π*sqrt lam)).fun_mul (time_e_jet lam uH)).congr_deriv
  simp [chartH,chartTime,shiftH,shiftTime]
  ring
theorem actual_areaE5_jet {lam uH:ℝ}(lp:0<lam)(hp:0<uH):
    HasDerivAt (areaE5 lam uH) ((uH/throatL lam)^3*(uH^4/(4*lam))) 0:=by
  unfold areaE5
  apply ((((true_deformU_jet lp uH uH).const_mul 2).exp).const_mul ((uH/throatL lam)^3)).congr_deriv
  rw [deformU_at_zero lp uH uH,mul_zero,exp_zero]
  unfold leadingU
  ring
theorem pulled_area_jet {lam uH:ℝ}(lp:0<lam)(hp:0<uH):
    HasDerivAt (pulledArea lam uH) ((uH/throatL lam)^3*(uH^4/(4*lam))) 0:=by
  unfold pulledArea
  apply (((H_e_jet lam uH).div_const (throatL lam)).pow 3).congr_deriv
  simp [chartH,shiftH]
  ring
theorem matching_thermal_jets {lam uH:ℝ}(lp:0<lam)(hp:0<uH):
    deriv (tempE lam uH) 0=deriv (pulledTemperature lam uH) 0∧
    deriv (areaE5 lam uH) 0=deriv (pulledArea lam uH) 0:=by
  rw [(actual_tempE_jet lp hp).deriv,(pulled_temp_jet lp hp).deriv,
    (actual_areaE5_jet lp hp).deriv,(pulled_area_jet lp hp).deriv]
  simp
#print axioms actual_tempE
#print axioms original_area_reduction
#print axioms matching_thermal_jets
end AdS5CFT4.Moduli.FullBlackD3.Decoupling
