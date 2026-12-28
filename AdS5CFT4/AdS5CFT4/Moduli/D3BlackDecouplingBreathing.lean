import AdS5CFT4.Moduli.D3BlackDecouplingFlux
import AdS5CFT4.Moduli.D3VolumeWarpPotential
/-! Actual first irrelevant breathing deformation of the full
black D3 family in the decoupling limit. Keep e=α′² as
the perturbation variable, so its nonzero first derivative
is not obscured by the vanishing derivative in α′ itself.
The physical sphere size is the previously verified U.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real Filter Set VolumeWarp
open scoped Topology
def deformC(lam uH e:ℝ):ℝ:=
    2*lam^2/(sqrt (e^2*uH^8+4*lam^2)+e*uH^4)
def deformU(lam uH u e:ℝ):ℝ:=log ((e*u^4+deformC lam uH e)/lam)/4
def leadingU(lam uH u:ℝ):ℝ:=(u^4-uH^4/2)/(4*lam)
theorem deformC_at_zero {lam:ℝ}(lp:0<lam)(uH:ℝ):deformC lam uH 0=lam:=by
  unfold deformC
  norm_num
  rw [sqrt_sq lp.le]
  field_simp [lp.ne'] <;>ring
theorem true_deformC_jet {lam:ℝ}(lp:0<lam)(uH:ℝ):
    HasDerivAt (deformC lam uH) (-(uH^4)/2) 0:=by
  have J:HasDerivAt (fun e:ℝ=>e^2*uH^8+4*lam^2) 0 0:=by
    simpa using (((hasDerivAt_pow 2 (0:ℝ)).mul_const (uH^8)).add_const (4*lam^2))
  have S:=J.sqrt (by positivity:0^2*uH^8+4*lam^2≠0)
  have D:HasDerivAt (fun e:ℝ=>sqrt (e^2*uH^8+4*lam^2)+e*uH^4) (uH^4) 0:=by
    simpa using S.fun_add ((hasDerivAt_id (0:ℝ)).mul_const (uH^4))
  unfold deformC
  apply ((hasDerivAt_const (0:ℝ) (2*lam^2)).div D (by positivity)).congr_deriv
  norm_num
  rw [sqrt_sq lp.le]
  field_simp [lp.ne'] <;>ring
theorem deformU_at_zero {lam:ℝ}(lp:0<lam)(uH u:ℝ):deformU lam uH u 0=0:=by
  unfold deformU
  rw [zero_mul,zero_add,deformC_at_zero lp uH,div_self lp.ne',log_one,zero_div]
theorem true_deformU_jet {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (deformU lam uH u) (leadingU lam uH u) 0:=by
  have D:=(((hasDerivAt_id (0:ℝ)).mul_const (u^4)).fun_add (true_deformC_jet lp uH)).div_const lam
  have p:(0*u^4+deformC lam uH 0)/lam≠0:=by
    rw [zero_mul,zero_add,deformC_at_zero lp uH,div_self lp.ne'];norm_num
  unfold deformU leadingU
  apply ((D.log p).div_const 4).congr_deriv
  simp only [Pi.add_apply,id_eq,zero_mul,zero_add,one_mul]
  rw [deformC_at_zero lp uH]
  field_simp [lp.ne'] <;>ring
theorem exact_deformC(lam uH a:ℝ):deformC lam uH (a^2)=reducedC lam uH a:=by
  unfold deformC reducedC
  rw [show (a^2)^2=a^4 by ring]
theorem original_radius_deformation {lam a:ℝ}(lp:0<lam)(ap:0<a)(uH u:ℝ):
    U (physicalL lam a) (physicalC lam uH a) (a*u)=deformU lam uH u (a^2):=by
  unfold U deformU physicalC
  rw [actual_flux_length_pow lp ap,exact_deformC]
  congr 2
  field_simp [lp.ne',ap.ne'] <;>ring
theorem actual_deformU_limit {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    Tendsto (fun a=>U (physicalL lam a) (physicalC lam uH a) (a*u)/a^2)
      (𝓝[>] 0) (𝓝 (leadingU lam uH u)):=by
  have l:=(true_deformU_jet lp uH u).tendsto_slope_zero_right
  rw [deformU_at_zero lp uH u] at l
  simp only [zero_add,sub_zero,smul_eq_mul] at l
  have S:Tendsto (fun a:ℝ=>a^2) (𝓝[>]0) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have t:=((continuous_id.pow 2).continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi 0)
      change Tendsto (fun a:ℝ=>a^2) (𝓝[>]0) (𝓝 ((0:ℝ)^2)) at t
      simpa using t
    · filter_upwards [self_mem_nhdsWithin] with a ap
      change 0<a at ap
      exact pow_pos ap 2
  apply (l.comp S).congr'
  filter_upwards [self_mem_nhdsWithin] with a ap
  rw [original_radius_deformation lp ap]
  simp [div_eq_mul_inv,mul_comm]
theorem leadingU_jet {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (leadingU lam uH) (u^3/lam) u:=by
  unfold leadingU
  apply (((hasDerivAt_pow 4 u).sub_const (uH^4/2)).div_const (4*lam)).congr_deriv
  field_simp [lp.ne'] <;>ring
def leadingFlux(lam uH u:ℝ):ℝ:=u^3*Black.lapse (throatL lam) uH u*(u^3/lam)
theorem true_leadingFlux_jet {lam u:ℝ}(lp:0<lam)(up:0<u)(uH:ℝ):
    HasDerivAt (leadingFlux lam uH) (32/(throatL lam)^2*leadingU lam uH u*u^3) u:=by
  have D:=(((hasDerivAt_pow 3 u).fun_mul (Black.lapse_derivative (throatL lam) uH up)).fun_mul
    ((hasDerivAt_pow 3 u).div_const lam))
  unfold leadingFlux
  apply D.congr_deriv
  unfold Black.lapse Black.lapseD leadingU
  have l:0<throatL lam:=by unfold throatL;positivity
  field_simp [lp.ne',l.ne',up.ne'] <;>ring
theorem physical_linear_breathing {lam u:ℝ}(lp:0<lam)(up:0<u)(uH:ℝ):
    deriv (fun s=>s^3*Black.lapse (throatL lam) uH s*deriv (leadingU lam uH) s) u/u^3=
      (32/(throatL lam)^2)*leadingU lam uH u:=by
  have E:(fun s=>s^3*Black.lapse (throatL lam) uH s*deriv (leadingU lam uH) s)=leadingFlux lam uH:=by
    funext s
    rw [(leadingU_jet lp uH s).deriv]
    rfl
  rw [E,(true_leadingFlux_jet lp up uH).deriv,mul_div_cancel_right₀ _ (pow_ne_zero 3 up.ne')]
#print axioms actual_deformU_limit
#print axioms physical_linear_breathing
end AdS5CFT4.Moduli.FullBlackD3.Decoupling
