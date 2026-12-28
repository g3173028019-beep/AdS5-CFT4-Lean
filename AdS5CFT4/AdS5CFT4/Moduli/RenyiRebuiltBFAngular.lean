import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! Post-CP3 reconstruction (not recovered original bytes).
A genuine compact H³ radial test on s=1+12t, t∈[0,1]. The angular factor
is the independent round S² measure 4π. No constant, nonnormalizable
mode on H³ is being used. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real MeasureTheory Set Filter
open scoped Topology
def bump(t:ℝ):ℝ:=t^2*(1-t)^2
def dbump(t:ℝ):ℝ:=2*t*(1-t)*(1-2*t)
def shellS(t:ℝ):ℝ:=1+12*t
def packet(t:ℝ):ℝ:=bump t/sinh (shellS t)
def dp(t:ℝ):ℝ:=dbump t/sinh (shellS t)-12*bump t*cosh (shellS t)/sinh (shellS t)^2
theorem bump_jet(t:ℝ):HasDerivAt bump (dbump t) t:=by
  apply (((hasDerivAt_pow 2 t)).mul ((((hasDerivAt_id t).neg).const_add 1).pow 2)).congr_deriv
  simp [dbump];ring
theorem shell_pos {t:ℝ}(ht:0≤t):0<shellS t:=by unfold shellS;linarith
theorem packet_jet {t:ℝ}(ht:0≤t):HasDerivAt packet (dp t) t:=by
  have a:=((hasDerivAt_id t).const_mul 12).const_add 1
  have b:0<sinh (shellS t):=sinh_pos_iff.mpr (shell_pos ht)
  apply ((bump_jet t).div a.sinh b.ne').congr_deriv
  simp only [dp,shellS,id_eq];field_simp [show sinh (1+12*t)≠0 by exact b.ne'] <;>ring
theorem edge_zero:packet 0=0 ∧ packet 1=0 ∧ dp 0=0 ∧ dp 1=0:=by norm_num [packet,dp,bump,dbump]
def angN(t:ℝ):ℝ:=12*sinh (shellS t)^2*packet t^2
def angD(t:ℝ):ℝ:=sinh (shellS t)^2*(dp t)^2/12
def surfaceWork(t:ℝ):ℝ:=cosh (shellS t)/sinh (shellS t)*bump t^2
def dW(t:ℝ):ℝ:=-12*bump t^2/sinh (shellS t)^2+2*cosh (shellS t)/sinh (shellS t)*bump t*dbump t
theorem work_jet {t:ℝ}(ht:0≤t):HasDerivAt surfaceWork (dW t) t:=by
  have a:=((hasDerivAt_id t).const_mul 12).const_add 1
  have b:0<sinh (shellS t):=sinh_pos_iff.mpr (shell_pos ht)
  have C:=(((a.cosh).div a.sinh b.ne').mul ((bump_jet t).pow 2))
  apply C.congr_deriv
  simp only [dW,shellS,id_eq,Pi.div_apply,Pi.pow_apply]
  field_simp [show sinh (1+12*t)≠0 by exact b.ne']
  rw [show cosh (1+12*t)^2=sinh (1+12*t)^2+1 by linarith [cosh_sq_sub_sinh_sq (1+12*t)]] <;>ring
theorem norm_density {t:ℝ}(ht:0≤t):angN t=12*bump t^2:=by
  unfold angN packet;field_simp [(sinh_pos_iff.mpr (shell_pos ht)).ne']
theorem dirichlet_density {t:ℝ}(ht:0≤t):
    angD t=(dbump t)^2/12+12*bump t^2-dW t:=by
  unfold angD dp dW
  field_simp [(sinh_pos_iff.mpr (shell_pos ht)).ne']
  linear_combination 144*bump t^2*(cosh_sq_sub_sinh_sq (shellS t))
private def normPrimitive(t:ℝ):ℝ:=t^5/5-2*t^6/3+6*t^7/7-t^8/2+t^9/9
private def gradPrimitive(t:ℝ):ℝ:=4*t^3/3-6*t^4+52*t^5/5-8*t^6+16*t^7/7
private theorem njet(t:ℝ):HasDerivAt normPrimitive (bump t^2) t:=by
  unfold normPrimitive
  apply (((((hasDerivAt_pow 5 t).div_const 5).sub (((hasDerivAt_pow 6 t).const_mul 2).div_const 3)).add (((hasDerivAt_pow 7 t).const_mul 6).div_const 7)).sub ((hasDerivAt_pow 8 t).div_const 2)).add ((hasDerivAt_pow 9 t).div_const 9) |>.congr_deriv
  simp [bump];ring
private theorem gjet(t:ℝ):HasDerivAt gradPrimitive ((dbump t)^2) t:=by
  unfold gradPrimitive
  have d:=(((((hasDerivAt_pow 3 t).const_mul 4).div_const 3).sub ((hasDerivAt_pow 4 t).const_mul 6)).add (((hasDerivAt_pow 5 t).const_mul 52).div_const 5)).sub ((hasDerivAt_pow 6 t).const_mul 8)
  apply (d.add (((hasDerivAt_pow 7 t).const_mul 16).div_const 7)).congr_deriv
  simp [dbump];ring
theorem measured_bump:(∫t in (0:ℝ)..1,bump t^2)=1/630 ∧ (∫t in (0:ℝ)..1,(dbump t)^2)=2/105:=by
  have c:Continuous (fun t=>bump t^2):=by unfold bump;fun_prop
  have d:Continuous (fun t=>(dbump t)^2):=by unfold dbump;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>njet t) (c.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>gjet t) (d.intervalIntegrable _ _)]
  norm_num [normPrimitive,gradPrimitive]
theorem angular_measures:(∫t in (0:ℝ)..1,angN t)=2/105 ∧ (∫t in (0:ℝ)..1,angD t)=13/630:=by
  have n:=measured_bump.1;have g:=measured_bump.2
  have C:Continuous (fun t=>bump t^2):=by unfold bump;fun_prop
  have D:Continuous (fun t=>(dbump t)^2):=by unfold dbump;fun_prop
  have H:Continuous shellS:=by unfold shellS;fun_prop
  have nonz:∀ t∈Icc (0:ℝ) 1,sinh (shellS t)≠0:=fun t ht=>(sinh_pos_iff.mpr (shell_pos ht.1)).ne'
  have a:ContinuousOn (fun t=>-12*bump t^2/sinh (shellS t)^2) (Icc 0 1):=
    (C.const_mul (-12)).continuousOn.div ((continuous_sinh.comp H).pow 2).continuousOn (fun t ht=>pow_ne_zero _ (nonz t ht))
  have b:ContinuousOn (fun t=>2*cosh (shellS t)/sinh (shellS t)*bump t*dbump t) (Icc 0 1):=
    ((((continuous_cosh.comp H).const_mul 2).continuousOn.div (continuous_sinh.comp H).continuousOn nonz).mul (show Continuous bump by unfold bump;fun_prop).continuousOn).mul (show Continuous dbump by unfold dbump;fun_prop).continuousOn
  have w:ContinuousOn dW (Icc 0 1):=a.add b
  have wi:IntervalIntegrable dW volume 0 1:=w.intervalIntegrable_of_Icc zero_le_one
  have work:(∫t in (0:ℝ)..1,dW t)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>work_jet ((by simpa [uIcc_of_le zero_le_one] using ht : t∈Icc 0 1).1)) wi]
    norm_num [surfaceWork,bump]
  constructor
  · rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun t ht=>norm_density ht.1.le),intervalIntegral.integral_const_mul,n];norm_num
  · rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun t ht=>dirichlet_density ht.1.le),
      intervalIntegral.integral_sub ((D.div_const 12).intervalIntegrable _ _ |>.add ((C.const_mul 12).intervalIntegrable _ _)) wi,
      intervalIntegral.integral_add ((D.div_const 12).intervalIntegrable _ _) ((C.const_mul 12).intervalIntegrable _ _),
      intervalIntegral.integral_div,intervalIntegral.integral_const_mul,g,n,work];norm_num
#print axioms angular_measures
end AdS5CFT4.Moduli.RenyiRebuilt
