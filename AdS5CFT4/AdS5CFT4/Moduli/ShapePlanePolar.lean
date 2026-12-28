import AdS5CFT4.Moduli.ShapePlaneMoments
/-! The original two-dimensional response of a spatially resolved
entanglement shape. The angular average is a change of variables in
the Cartesian source integral, not a radial-source restriction. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Filter Set MeasureTheory AdS5CFT4.Gauge.ShearPlane
open scoped Topology
def ray(r θ:ℝ):ℝ×ℝ:=(r*cos θ,r*sin θ)
def meanCircle(f:ℝ×ℝ→ℝ)(r:ℝ):ℝ:=(1/(2*π))*∫θ in Ioo (-π) π,f (ray r θ)
def originalNormal(z:ℝ)(f:ℝ×ℝ→ℝ):ℝ:=∫v:ℝ×ℝ,(deriv (fun w=>K w v.1 v.2) z/z^3)*f v
theorem measure_angle:(∫_ in Ioo (-π) π,(1:ℝ))=2*π:=by
  rw [integral_const];simp only [MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one]
  rw [volume_real_Ioo_of_le (by linarith [pi_pos])];ring
theorem circle_meas (f:ℝ×ℝ→ℝ)(c:Continuous f):Measurable (meanCircle f):=by
  have v:Continuous (fun p:ℝ×ℝ=>f (ray p.1 p.2)):=c.comp (by unfold ray;fun_prop)
  have i:=v.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioo (-π) π))
  exact measurable_const.mul i.measurable
theorem circle_bound (f:ℝ×ℝ→ℝ)(M:ℝ)(bd:∀x,|f x|≤M)(r:ℝ):|meanCircle f r|≤M:=by
  have I:IntegrableOn (fun _:ℝ=>M) (Ioo (-π) π):=integrableOn_const (by simp)
  have B:=norm_integral_le_of_norm_le (f:=fun θ=>f (ray r θ)) I (Eventually.of_forall (fun θ=>by simpa only [Real.norm_eq_abs] using bd (ray r θ)))
  have c:(∫_ in Ioo (-π) π,M)=M*(2*π):=by
    conv_lhs=>congr;rfl;intro θ;rw [←mul_one M]
    rw [integral_const_mul,measure_angle]
  rw [Real.norm_eq_abs,c] at B
  simpa [meanCircle,abs_mul,abs_of_pos (show 0<(1:ℝ)/(2*π) by positivity),pi_ne_zero,field] using mul_le_mul_of_nonneg_left B (show 0≤(1:ℝ)/(2*π) by positivity)
theorem original_shell {z:ℝ}(zp:0<z)(f:ℝ×ℝ→ℝ)(c:Continuous f)(M:ℝ)(bd:∀x,|f x|≤M):
    originalNormal z f=∫r in Ioi 0,shell z r*meanCircle f r:=by
  let F:=fun (p:ℝ×ℝ)=>((1/(2*π))*shell z p.1)*f (ray p.1 p.2)
  have q:∀p:ℝ×ℝ,p.1 • ((deriv (fun w=>K w (polarCoord.symm p).1 (polarCoord.symm p).2) z/z^3)*f (polarCoord.symm p))=F p:=by
    rintro ⟨r,θ⟩
    have unit:(r*cos θ)^2+(r*sin θ)^2=r^2:=by rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
    have b:=true_shell zp r _ _ unit
    simp only [polarCoord_symm_apply,smul_eq_mul,F,ray]
    rw [←b];field_simp [pi_ne_zero] <;>ring
  have sc:Continuous (shell z):=by unfold shell;fun_prop (disch:= first | positivity | intro x;positivity)
  have cup:Continuous F:=by dsimp [F];apply Continuous.mul ((continuous_const.mul (sc.comp continuous_fst))) (c.comp ?_);unfold ray;fun_prop
  have bi:=((shell_int zp).norm.const_mul ((1/(2*π))*M))
  have one:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioo (-π) π):=integrableOn_const (by simp)
  have FI:IntegrableOn F (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume):=by
    rw [IntegrableOn,←Measure.prod_restrict]
    apply (bi.mul_prod one).mono' cup.aestronglyMeasurable
    filter_upwards with p;simp only [F,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<(1:ℝ)/(2*π) by positivity),mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left (bd (ray p.1 p.2)) (show 0≤1/(2*π)*|shell z p.1| by positivity)]
  unfold originalNormal;rw [←integral_comp_polarCoord_symm,polarCoord_target];simp_rw [q]
  change (∫x in Ioi 0 ×ˢ Ioo (-π) π,F x ∂volume.prod volume)=_
  rw [setIntegral_prod F FI];apply setIntegral_congr_fun measurableSet_Ioi;intro r _
  dsimp [F,meanCircle];rw [integral_const_mul];ring
#print axioms original_shell
#print axioms circle_bound
end AdS5CFT4.Moduli.Shape
