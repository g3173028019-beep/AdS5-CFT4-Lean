import AdS5CFT4.Localization.BoundaryFlavorPhysical
/-! The genuine precision-shifted Gaussian and all fixed
radial moments. At fixed rank N, qg²/8=a² held constant, the
actual boundary-coupled localized measure concentrates on a
width-reduced N²-dimensional Gaussian radius law. -/
noncomputable section
open Real Filter MeasureTheory Finset Matrix
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
open BoundaryNeumann MassRadius
def precision(a:ℝ):ℝ:=1+a^2
def targetWidth(a:ℝ):ℝ:=(sqrt (precision a))⁻¹
theorem prec_pos(a:ℝ):0<precision a:=by unfold precision;positivity
theorem targetWidth_pos(a:ℝ):0<targetWidth a:=inv_pos.mpr (sqrt_pos.mpr (prec_pos a))
theorem targetWidth_inv(a:ℝ):targetWidth a^2=(precision a)⁻¹:=by
  unfold targetWidth
  rw [inv_pow,sq_sqrt (prec_pos a).le]
theorem halfsq_R{N:ℕ}(x:cartan N):halfsq x=R x/2:=by
  unfold halfsq R
  rw [sum_div]
def targetDensity{N:ℕ}(a:ℝ)(k:ℕ)(x:cartan N):ℝ:=
  exp (-precision a*halfsq x)*(weylWeight x*(R x)^k)
theorem targetVolume(N:ℕ)(a:ℝ)(k:ℕ):
    (∫x:cartan N,targetDensity a k x)=sqrtTwoPi^N*target N a k:=by
  unfold target
  rw [integral_weylMeasure,←volumeUnit]
  apply integral_congr_ae
  filter_upwards with x
  unfold targetDensity gweight precision
  rw [halfsq_R,show -(1+a^2)*(R x/2)=-(R x/2)+(-(a^2)*R x/2) by ring,exp_add]
  ring
theorem targetScale(N:ℕ)(a:ℝ)(k:ℕ):
    target N a k=targetWidth a^N*targetWidth a^(2*(N.choose 2))*targetWidth a^(2*k)*
      (step k ((N:ℝ)^2)*partition N):=by
  let v:=targetWidth a
  have V:0<v:=targetWidth_pos a
  have T:=(Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan N))
    (targetDensity (N:=N) a k) (inv_nonneg.mpr V.le))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv] at T
  have X:precision a*v^2=1:=by dsimp [v];rw [targetWidth_inv,mul_inv_cancel₀ (prec_pos a).ne']
  have E(x:cartan N):targetDensity a k (v•x)=
      (v^(2*(N.choose 2))*v^(2*k))*(gweight x*(weylWeight x*(R x)^k)):=by
    unfold targetDensity weylWeight gweight
    rw [halfsq_scale,det_scale,radius_scale]
    simp only [mul_pow,←pow_mul]
    rw [Nat.mul_comm (N.choose 2) 2]
    rw [show -precision a*(v^2*halfsq x)=-(precision a*v^2)*halfsq x by ring,X]
    ring
  simp only [E,integral_const_mul,volumeUnit,←integral_weylMeasure,radial_integral,targetVolume,smul_eq_mul,inv_pow] at T
  have H:sqrtTwoPi≠0:=sqtpPos.ne'
  apply (mul_left_cancel₀ (pow_ne_zero N H))
  calc
    _ = v^N*((v^N)⁻¹*(sqrtTwoPi^N*target N a k)) :=by field_simp [V.ne']
    _ = _ :=by rw [←T];dsimp [v];ring

theorem moving_moments(N:ℕ){a:ℝ}(A:0<a)(k:ℕ):
    Tendsto (fun q:ℕ↦physicalJ N a q k/((width a q)^(2*k)*physicalJ N a q 0)) atTop
      (𝓝 ((precision a)⁻¹^k*step k ((N:ℝ)^2))) :=by
  have T0:target N a 0≠0:=by
    rw [targetScale]
    simp only [mul_zero,pow_zero,step,one_mul,mul_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (targetWidth_pos a).ne')
      (pow_ne_zero _ (targetWidth_pos a).ne')) (partition_pos N).ne'
  have T:=(actual_limit N a k).div (actual_limit N a 0) T0
  have E:target N a k/target N a 0=(precision a)⁻¹^k*step k ((N:ℝ)^2):=by
    rw [targetScale,targetScale]
    simp only [mul_zero,pow_zero,step,one_mul,mul_one]
    rw [pow_mul (targetWidth a) 2 k,targetWidth_inv]
    field_simp [(targetWidth_pos a).ne',(partition_pos N).ne']
    <;>ring
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q Q
  rw [true_dilation N A Q,true_dilation N A Q]
  simp only [mul_zero,pow_zero,mul_one]
  have H:=width_pos A Q
  have C:=factor_pos N A Q
  rw [show width a q^(2*k)*(normFactor N a q*numerator N a q 0)=
    (normFactor N a q*width a q^(2*k))*numerator N a q 0 by ring,
    mul_div_mul_left _ _ (mul_ne_zero C.ne' (pow_ne_zero _ H.ne'))]
  rfl
#print axioms targetScale
#print axioms moving_moments
end AdS5CFT4.Localization.BoundaryFlavor
