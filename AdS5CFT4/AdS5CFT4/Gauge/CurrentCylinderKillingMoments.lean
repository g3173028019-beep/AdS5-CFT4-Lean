import AdS5CFT4.Gauge.CurrentCylinderKilling
/-! Actual endpoint-zero polar identities and a locally dominated
parameter derivative of the Fourier moment. The angular Killing
projection is evaluated independently of the bulk oscillator sum. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Killing
open Real Filter Set MeasureTheory
open scoped Topology Interval
def J(c:ℝ):ℝ:=∫θ in (0:ℝ)..π,cos (2*θ)/(D c θ)^2
lemma I1cont {c:ℝ}(cp:1<c):Continuous (fun θ=>cos θ*sin θ^2/(D c θ)^3):=
    (continuous_cos.mul (continuous_sin.pow 2)).div
      ((continuous_const.sub continuous_cos).pow 3) (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')
lemma I2cont {c:ℝ}(cp:1<c):Continuous (fun θ=>sin θ^4/(D c θ)^4):=
    (continuous_sin.pow 4).div ((continuous_const.sub continuous_cos).pow 4)
      (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')
lemma Jcont {c:ℝ}(cp:1<c):Continuous (fun θ=>cos (2*θ)/(D c θ)^2):=
    (continuous_cos.comp (continuous_const.mul continuous_id)).div
      ((continuous_const.sub continuous_cos).pow 2) (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')
theorem I2_I1 {c:ℝ}(cp:1<c):I2 c=I1 c:=by
  have A(θ:ℝ):HasDerivAt (fun t=>sin t^3/(D c t)^3)
      (3*(cos θ*sin θ^2/(D c θ)^3)-3*(sin θ^4/(D c θ)^4)) θ:=by
    have d: D c θ≠0:=(D_pos cp θ).ne'
    convert ((hasDerivAt_sin θ).pow 3).div ((D_first c θ).pow 3) (pow_ne_zero _ d) using 1
    simp only [Pi.pow_apply];field_simp [d] <;>ring
  have F:IntervalIntegrable (fun θ=>3*(cos θ*sin θ^2/(D c θ)^3)) volume 0 π:=((I1cont cp).const_mul (3:ℝ)).intervalIntegrable 0 π
  have G:IntervalIntegrable (fun θ=>3*(sin θ^4/(D c θ)^4)) volume 0 π:=((I2cont cp).const_mul (3:ℝ)).intervalIntegrable 0 π
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun θ _=>A θ) (F.sub G)
  rw [intervalIntegral.integral_sub F G,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  norm_num [sin_pi,sin_zero] at H
  unfold I1 I2;linarith
theorem I1_J {c:ℝ}(cp:1<c):I1 c=J c/2:=by
  have A(θ:ℝ):HasDerivAt (fun t=>cos t*sin t/(D c t)^2)
      (cos (2*θ)/(D c θ)^2-2*(cos θ*sin θ^2/(D c θ)^3)) θ:=by
    have d: D c θ≠0:=(D_pos cp θ).ne'
    convert ((hasDerivAt_cos θ).mul (hasDerivAt_sin θ)).div ((D_first c θ).pow 2) (pow_ne_zero _ d) using 1
    simp only [Pi.pow_apply,Pi.mul_apply]
    have H:cos (2*θ)=cos θ^2-sin θ^2:=by rw [cos_two_mul];nlinarith [sin_sq_add_cos_sq θ]
    rw [H]
    field_simp [d] <;>ring
  have F:IntervalIntegrable (fun θ=>cos (2*θ)/(D c θ)^2) volume 0 π:=(Jcont cp).intervalIntegrable _ _
  have G:IntervalIntegrable (fun θ=>2*(cos θ*sin θ^2/(D c θ)^3)) volume 0 π:=((I1cont cp).const_mul _).intervalIntegrable _ _
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun θ _=>A θ) (F.sub G)
  rw [intervalIntegral.integral_sub F G,intervalIntegral.integral_const_mul] at H
  simp only [sin_pi,sin_zero,mul_zero,zero_div,sub_self] at H
  unfold I1 J;linarith

def q(c θ:ℝ):ℝ:=-cos (2*θ)/(D c θ)^2
lemma q_cont {c:ℝ}(cp:1<c):Continuous (q c):=by
  exact ((continuous_cos.comp (continuous_const.mul continuous_id)).neg).div
    ((continuous_const.sub continuous_cos).pow 2) (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')
lemma f_jet {c:ℝ}(cp:1<c)(θ:ℝ):HasDerivAt (fun t=>f t 2 θ) (q c θ) c:=by
  have A:HasDerivAt (fun t=>D t θ) 1 c:=by
    convert (hasDerivAt_id c).sub_const (cos θ) using 1;rfl
  convert (hasDerivAt_const c (cos (2*θ))).div A (D_pos cp θ).ne' using 1
  · funext t;simp [f]
  · unfold q;simp

theorem J_parameter {c:ℝ}(cp:1<c):HasDerivAt (moment · 2) (-J c) c:=by
  let u:ℝ:=(c+1)/2
  have up:1<u:=by dsimp [u];linarith
  have uc:u<c:=by dsimp [u];linarith
  have V:Ioi u∈𝓝 c:=Ioi_mem_nhds uc
  let μ:=volume.restrict (Ioc (0:ℝ) π)
  have B(x:ℝ)(hx:x∈Ioi u)(θ:ℝ):‖q x θ‖≤1/(u-1)^2:=by
    have xp:1<x:=up.trans hx
    have lo:u-1≤D x θ:=by unfold D;linarith [cos_le_one θ,show u<x from hx]
    unfold q
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (pow_pos (D_pos xp θ) 2)]
    calc
      _≤1/(D x θ)^2:=div_le_div_of_nonneg_right (abs_cos_le_one _) (pow_nonneg (D_pos xp θ).le 2)
      _≤_:=div_le_div_of_nonneg_left (by positivity) (pow_pos (sub_pos.mpr up) 2)
        (pow_le_pow_left₀ (by linarith) lo _)
  have e:∀ᶠt:ℝ in 𝓝 c,AEStronglyMeasurable (f t 2) μ:=
    Filter.Eventually.mono V (fun t ht=>(cont_f (up.trans ht) 2).aestronglyMeasurable)
  have I:Integrable (f c 2) μ:=(intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp (int_f cp 2)
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun t=>f t 2)
     (F':=q) (s:=Ioi u) (bound:=fun _=>1/(u-1)^2) V e I (q_cont cp).aestronglyMeasurable
     (Eventually.of_forall fun θ x hx=>B x hx θ) (integrable_const _)
     (Eventually.of_forall fun θ x hx=>f_jet (up.trans hx) θ)
  unfold moment J
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  convert H.2 using 1
  unfold q
  simp [neg_div,integral_neg,μ]

#print axioms I1_J
#print axioms I2_I1
#print axioms J_parameter
end AdS5CFT4.Gauge.CurrentCylinder.Killing
