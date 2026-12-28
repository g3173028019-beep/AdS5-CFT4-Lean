import AdS5CFT4.Moduli.RenyiRebuiltBFAngular
import AdS5CFT4.Moduli.RenyiRebuiltBFRadial
/-! Original static KG sector with m²L²=-4; positive overall
thermal circle and round S² factors suppressed. The test is the true
product of the reconstructed compact H³ packet and the regular
normalizable exterior radial function. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Filter MeasureTheory Set AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology Interval
def joint(h b z t:ℝ):ℝ:=density h b 0 z*angN t+angD t/(2*(z+b)^3)
theorem physical_product {h b z:ℝ}(hh:0<h)(bp:0<b)(zp:0<z)(t:ℝ):
    let r:=sqrt (z+h^2)
    r^3/(2*r)*((f (mass h) r*(deriv (field h b) r)^2-4*field h b r^2)*angN t+
      field h b r^2/r^2*angD t)=joint h b z t:=by
  dsimp only
  let r:=sqrt (z+h^2)
  have rp:0<r:=by dsimp [r];positivity
  have e:r^2=z+h^2:=sq_sqrt (by positivity)
  have hr:h≤r:=by nlinarith [sq_nonneg (r-h)]
  have a:=measured_density hh bp zp 0
  change r^3*(f (mass h) r*(deriv (field h b) r)^2+(0/r^2-4)*field h b r^2)/(2*r)=density h b 0 z at a
  simp only [zero_div,zero_sub] at a
  have bval:field h b r^2=1/(z+b)^3:=by rw [field_sq bp hh hr,e];ring
  change r^3/(2*r)*((f (mass h) r*(deriv (field h b) r)^2-4*field h b r^2)*angN t+
      field h b r^2/r^2*angD t)=_
  rw [joint,←a]
  have w:r^3/(2*r)*(field h b r^2/r^2*angD t)=angD t/(2*(z+b)^3):=by rw [bval];field_simp [rp.ne',show z+b≠0 by positivity] <;>ring
  rw [mul_add,w];ring
theorem joint_angular {b z:ℝ}(bp:0<b)(zp:0<z)(h:ℝ):
    (∫t in (0:ℝ)..1,joint h b z t)=(2/105)*density h b (13/12) z:=by
  have cn:ContinuousOn angN (Icc 0 1):=by
    apply (show Continuous (fun t=>12*bump t^2) by unfold bump;fun_prop).continuousOn.congr
    intro t ht;exact norm_density ht.1
  have cd:ContinuousOn angD (Icc 0 1):=by
    have H:Continuous shellS:=by unfold shellS;fun_prop
    have nz:∀t∈Icc (0:ℝ) 1,sinh (shellS t)≠0:=fun t ht=>(sinh_pos_iff.mpr (shell_pos ht.1)).ne'
    have P:Continuous bump:=by unfold bump;fun_prop
    have D:Continuous dbump:=by unfold dbump;fun_prop
    have W:ContinuousOn dp (Icc 0 1):=by
      unfold dp
      exact (D.continuousOn.div (continuous_sinh.comp H).continuousOn nz).sub (((P.const_mul 12).mul (continuous_cosh.comp H)).continuousOn.div ((continuous_sinh.comp H).pow 2).continuousOn (fun t ht=>pow_ne_zero _ (nz t ht)))
    unfold angD
    exact (((continuous_sinh.comp H).pow 2).continuousOn.mul (W.pow 2)).div_const 12
  have ni:IntervalIntegrable angN volume 0 1:=cn.intervalIntegrable_of_Icc zero_le_one
  have di:IntervalIntegrable angD volume 0 1:=cd.intervalIntegrable_of_Icc zero_le_one
  unfold joint
  rw [intervalIntegral.integral_add (ni.const_mul _) (di.div_const _),intervalIntegral.integral_const_mul,intervalIntegral.integral_div,angular_measures.1,angular_measures.2]
  unfold density;field_simp [show z+b≠0 by positivity] <;>ring
theorem genuine_negative {q:ℝ}(hq:48≤q):
    (∫z in Ioi (0:ℝ),∫t in (0:ℝ)..1,joint (H q) (1/6) z t)≤ -(197/143360:ℝ):=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>joint_angular (by norm_num : 0<(1:ℝ)/6) hz.out _),
    integral_const_mul]
  have n:=radial_negative hq
  nlinarith only [n]
theorem bolt_value(h b:ℝ):field h b h=(sqrt b)⁻¹^3:=by simp [field]
theorem normalizable(h b:ℝ):Tendsto (fun r=>r^3*field h b r) atTop (𝓝 1):=by
  let p:=fun s:ℝ=> (sqrt (1+(b-h^2)*s^2))⁻¹^3
  have c:ContinuousAt p 0:=by unfold p;fun_prop (disch:=norm_num)
  have lim:=c.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0))
  simp [p] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  have e:r^2-h^2+b=r^2*(1+(b-h^2)*(r⁻¹)^2):=by field_simp [rp.ne'];ring
  change (sqrt (1+(b-h^2)*(r⁻¹)^2)^3)⁻¹=r^3*field h b r
  rw [←inv_pow]
  unfold field
  rw [e,sqrt_mul (sq_nonneg _),sqrt_sq rp.le]
  by_cases E:sqrt (1+(b-h^2)*(r⁻¹)^2)=0
  · rw [E];simp
  · field_simp [rp.ne',E] <;>ring
#print axioms physical_product
#print axioms genuine_negative
#print axioms bolt_value
#print axioms normalizable
end AdS5CFT4.Moduli.RenyiRebuilt
