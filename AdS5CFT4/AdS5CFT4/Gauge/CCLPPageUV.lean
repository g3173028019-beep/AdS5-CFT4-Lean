import AdS5CFT4.Gauge.CCLPPageElectric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Boundary Gauss-flux limit of the actual original electric field
and raised metric. Integrate the resulting smooth angular density.
The Page CS contribution is handled independently; no charge formula
is used in deriving this UV flux. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real Filter Matrix MeasureTheory
open scoped Topology BigOperators
theorem electricBar_cont {a b m q s:ℝ}(A:xi a≠0)(B:xi b≠0)(D:dTheta a b s≠0)(sp:0<s)(su:s<1):
    ContinuousAt (electricBar a b m q s) 0:=by
  have M:=metricBar_cont (m:=m) (q:=q) A B D
  have V:=metricBar_inv_cont (m:=m) (q:=q) A B D sp su
  have J:ContinuousAt (fun y:ℝ=>(metricBar a b m q s y).det) 0:=continuous_id.matrix_det.continuousAt.comp M
  have K(j:Ang):ContinuousAt (fun y:ℝ=>(metricBar a b m q s y)⁻¹ 0 j) 0:=
    (continuousAt_pi.mp ((continuousAt_pi.mp V) 0)) j
  unfold electricBar fieldBar radBar rhoBar
  fun_prop (disch:=norm_num)
theorem boundary_electric {a b m q s:ℝ}(A:0<xi a)(B:0<xi b)(D:0<dTheta a b s)(sp:0<s)(su:s<1):
    electricBar a b m q s 0=2*sqrt 3*q*sqrt (s*(1-s))/(xi a*xi b):=by
  unfold electricBar
  have I:(diagonal (boundaryDiag a b s))⁻¹=diagonal (fun j=>(boundaryDiag a b s j)⁻¹):=by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;>fin_cases j <;> norm_num [boundaryDiag,Matrix.diagonal_apply,Matrix.one_apply,A.ne',B.ne',D.ne',sp.ne',(sub_pos.mpr su).ne']
  rw [boundary_det a b m q s A.ne' B.ne' D.ne',actual_boundary_metric,I]
  norm_num [radBar,rhoBar,Fin.sum_univ_succ,fieldBar,electricForm,omega,unit,boundaryDiag,Matrix.diagonal_apply,Pi.inv_apply,Ring.inverse_eq_inv]
  have E:sqrt (s*(1-s)/(xi a^2*xi b^2))=sqrt (s*(1-s))/(xi a*xi b):=by
    rw [show xi a^2*xi b^2=(xi a*xi b)^2 by ring,sqrt_div (by positivity),sqrt_sq (by positivity)]
  simp only [neg_div,neg_neg,E]
  field_simp [A.ne',B.ne',D.ne']
  <;>ring
theorem actual_UV_electric {a b m q s:ℝ}(A:0<xi a)(B:0<xi b)(D:0<dTheta a b s)(sp:0<s)(su:s<1):
    Tendsto (fun r:ℝ=>rawElectric a b m q r s) atTop
      (𝓝 (2*sqrt 3*q*sqrt (s*(1-s))/(xi a*xi b))):=by
  have y0:Tendsto (fun r:ℝ=>(r^2)⁻¹) atTop (𝓝 0):=by
    simpa only [←inv_pow,zero_pow (by decide:2≠0)] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have T: Tendsto (fun r:ℝ=>electricBar a b m q s (r^2)⁻¹) atTop
      (𝓝 (electricBar a b m q s 0)):=(electricBar_cont A.ne' B.ne' D.ne' sp su).tendsto.comp y0
  rw [boundary_electric A B D sp su] at T
  have M:=metricBar_cont (m:=m) (q:=q) A.ne' B.ne' D.ne'
  have J:ContinuousAt (fun y:ℝ=>(metricBar a b m q s y).det) 0:=continuous_id.matrix_det.continuousAt.comp M
  have P: (metricBar a b m q s 0).det≠0:=by rw [boundary_det a b m q s A.ne' B.ne' D.ne'];exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero sp.ne' (sub_pos.mpr su).ne')) (mul_ne_zero (pow_ne_zero _ A.ne') (pow_ne_zero _ B.ne'))
  have K:∀ᶠ r:ℝ in atTop,(metricBar a b m q s (r^2)⁻¹).det≠0:=
    (J.tendsto.comp y0).eventually_ne P
  have R:ContinuousAt (radBar a b m q) 0:=by unfold radBar;fun_prop
  have R0:radBar a b m q 0=1:=by simp [radBar]
  have B0:∀ᶠ r:ℝ in atTop,radBar a b m q (r^2)⁻¹≠0:=by
    have E:=R.tendsto.comp y0
    rw [R0] at E
    exact E.eventually_ne one_ne_zero
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),K,B0] with r rp N Q
  have X:0<rho a b (r^2) s:=rho_pos (sq_pos_of_pos rp) sp.le su.le
  obtain ⟨M1,T1⟩:=actual_rescaling (m:=m) (q:=q) rp X.ne'
  have H:rhoBar a b s (r^2)⁻¹=rho a b (r^2) s/r^2:=by unfold rhoBar rho;field_simp [rp.ne'];ring
  have HB:rhoBar a b s (r^2)⁻¹≠0:=by rw [H];exact div_ne_zero X.ne' (pow_ne_zero _ rp.ne')
  have G:deltaR a b m q r≠0:=by
    intro F;rw [F,mul_zero,zero_div] at T1;exact (div_ne_zero Q HB) T1
  have D':(metricTangent a b m q (r^2) s).det≠0:=by
    intro E;rw [M1,det_smul,E,mul_zero] at N;exact N rfl
  exact (actual_gauss_integrand rp X.ne' G D').symm
theorem boundary_theta_density {a b q θ:ℝ}(A:0<xi a)(B:0<xi b)(th:θ∈Set.Ioo (0:ℝ) (π/2)):
    2*sqrt 3*q*sqrt (sin θ^2*(1-sin θ^2))/(xi a*xi b)=2*sqrt 3*q*sin θ*cos θ/(xi a*xi b):=by
  have SN:0<sin θ:=sin_pos_of_mem_Ioo ⟨th.1,by linarith [th.2,pi_pos]⟩
  have CN:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [th.1,pi_pos],th.2⟩
  have E:1-sin θ^2=cos θ^2:=by nlinarith [sin_sq_add_cos_sq θ]
  rw [E,sqrt_mul (sq_nonneg _),sqrt_sq SN.le,sqrt_sq CN.le]
  ring
def boundaryGaussCharge(a b q:ℝ):ℝ:=
    (2*π)^2/(16*π)*(∫θ in (0:ℝ)..π/2,2*sqrt 3*q*sqrt (sin θ^2*(1-sin θ^2))/(xi a*xi b))
theorem actual_Gauss_charge {a b q:ℝ}(al:-1<a)(au:a<1)(bl:-1<b)(bu:b<1):
    boundaryGaussCharge a b q=sqrt 3*π*q/(4*xi a*xi b):=by
  have A:=xi_pos al au
  have B:=xi_pos bl bu
  unfold boundaryGaussCharge
  have E:(∫θ in (0:ℝ)..π/2,2*sqrt 3*q*sqrt (sin θ^2*(1-sin θ^2))/(xi a*xi b))=
      ∫θ in (0:ℝ)..π/2,(sqrt 3*q/(xi a*xi b))*sin (2*θ):=by
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
    intro θ H
    dsimp only
    rw [boundary_theta_density A B H,sin_two_mul]
    ring
  rw [E,intervalIntegral.integral_const_mul]
  have I:(∫θ in (0:ℝ)..π/2,sin (2*θ))=1:=by
    rw [intervalIntegral.integral_comp_mul_left (f:=sin) (c:=2) (by norm_num)]
    rw [show (2:ℝ)*(π/2)=π by ring]
    norm_num [integral_sin]
  rw [I]
  field_simp [pi_ne_zero,A.ne',B.ne']
  <;>ring
#print axioms actual_UV_electric
#print axioms actual_Gauss_charge
end AdS5CFT4.Gauge.CCLP
