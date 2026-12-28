import AdS5CFT4.Localization.BoundaryFlavorShortSectors
/-! Actual high-winding Wilson trace under the many-boundary-hyper
hemisphere. The rescaled source may vary with q; there is a fixed
positive Weyl envelope, so the joint limit is not a formal power-series
resummation. Physical circle insertion is the standard localized
exponential character input. -/
noncomputable section
open Real Filter MeasureTheory Finset
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
open MassLinear MassRadius BoundaryNeumann
def lineTrace{N:ℕ}(u:ℝ)(x:cartan N):ℝ:=∑i:Fin N,exp (u*x i)
theorem lineTrace_nonneg{N:ℕ}(u:ℝ)(x:cartan N):0≤lineTrace u x:=sum_nonneg fun _ _↦(exp_pos _).le
theorem lineTrace_bound{N:ℕ}(u:ℝ)(x:cartan N):lineTrace u x≤N*exp (|u| *size x):=by
  unfold lineTrace
  calc
    _≤∑i:Fin N,exp (|u| *size x):=by
      apply sum_le_sum;intro i _
      apply exp_le_exp.mpr
      exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (coord_le x i) (abs_nonneg u))
    _=_:=by simp
theorem lineTrace_limit{N:ℕ}{t:ℕ→ℝ}{u:ℝ}(H:Tendsto t atTop (𝓝 u))(x:cartan N):
    Tendsto (fun q:ℕ↦lineTrace (t q) x) atTop (𝓝 (lineTrace u x)):=by
  unfold lineTrace
  exact tendsto_finsetSum _ (fun i _↦Real.continuous_exp.continuousAt.tendsto.comp (H.mul_const (x i)))
def JLine(N:ℕ)(a:ℝ)(q:ℕ)(u:ℝ):ℝ:=
  ∫x:cartan N,lineTrace u x*weight a q x ∂weylMeasure N
def targetLine(N:ℕ)(a u:ℝ):ℝ:=
  ∫x:cartan N,lineTrace u x*exp (-(a^2)*R x/2) ∂weylMeasure N
theorem bound_line{N:ℕ}(a:ℝ){q:ℕ}(Q:0<q){u M:ℝ}(H:|u|≤M)(x:cartan N):
    |lineTrace u x*weight a q x|≤(N:ℝ)*exp ((M+2*|a| *N^2)*size x):=by
  rw [abs_mul,abs_of_nonneg (lineTrace_nonneg _ _)]
  have E:=lineTrace_bound u x
  have B:lineTrace u x≤(N:ℝ)*exp (M*size x):=
    E.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right H (size_nonneg x))) (Nat.cast_nonneg N))
  calc
    _≤(N*exp (M*size x))*exp (2*|a| *(N:ℝ)^2*size x):=
      mul_le_mul B (weight_bound a Q x) (abs_nonneg _) (by positivity)
    _=_:=by rw [mul_assoc,←exp_add,add_mul]
theorem moving_trace(N:ℕ)(a:ℝ){t:ℕ→ℝ}{u:ℝ}(H:Tendsto t atTop (𝓝 u)):
    Tendsto (fun q:ℕ↦JLine N a q (t q)) atTop (𝓝 (targetLine N a u)):=by
  unfold JLine targetLine
  apply tendsto_integral_filter_of_dominated_convergence (fun x:cartan N↦N*exp ((|u|+1+2*|a| *N^2)*size x))
  · exact .of_forall (fun q↦((show Continuous (lineTrace (N:=N) (t q)) by unfold lineTrace;fun_prop).measurable.mul (weight_meas N a q)).aestronglyMeasurable)
  · have E:∀ᶠ q in atTop,|t q|≤|u|+1:=(H.abs.eventually (Iio_mem_nhds (by linarith))).mono fun q Q↦le_of_lt Q
    filter_upwards [eventually_gt_atTop (0:ℕ),E] with q Q B
    exact ae_of_all _ (fun x↦by rw [Real.norm_eq_abs];exact bound_line a Q B x)
  · exact (size_exp N (|u|+1+2*|a| *N^2)).const_mul _
  · exact ae_of_all _ (fun x↦(lineTrace_limit H x).mul (weight_limit a x))
theorem trace_integral(N:ℕ)(u:ℝ):
    (∫x:cartan N,lineTrace u x ∂weylMeasure N)=∑i:Fin N,sourceIntegral (singleSource i u):=by
  have E(i:Fin N)(x:cartan N):lin (singleSource i u) x=u*x i:=by
    simp [lin,singleSource,ite_mul]
  unfold lineTrace
  rw [integral_finsetSum _ (fun i _↦by simpa only [E] using finite_exp (singleSource i u))]
  apply sum_congr rfl;intro i _
  have M:=mgf_eq (singleSource i u) 1
  simpa [ProbabilityTheory.mgf,E] using M

def targetLineDensity{N:ℕ}(a u:ℝ)(x:cartan N):ℝ:=
  exp (-precision a*halfsq x)*(weylWeight x*lineTrace u x)
theorem targetLineVolume(N:ℕ)(a u:ℝ):
    (∫x:cartan N,targetLineDensity a u x)=sqrtTwoPi^N*targetLine N a u:=by
  unfold targetLine
  rw [integral_weylMeasure,←volumeUnit]
  apply integral_congr_ae
  filter_upwards with x
  unfold targetLineDensity gweight precision
  rw [halfsq_R,show -(1+a^2)*(R x/2)=-(R x/2)+(-(a^2)*R x/2) by ring,exp_add]
  ring
theorem trace_scale{N:ℕ}(u v:ℝ)(x:cartan N):lineTrace u (v•x)=lineTrace (u*v) x:=by
  unfold lineTrace
  simp [Pi.smul_apply,smul_eq_mul,mul_assoc]
theorem target_line_scale(N:ℕ)(a u:ℝ):
    targetLine N a u=targetWidth a^N*targetWidth a^(2*(N.choose 2))*
      (∑i:Fin N,sourceIntegral (singleSource i (u*targetWidth a))):=by
  let v:=targetWidth a
  have V:0<v:=targetWidth_pos a
  have T:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan N))
    (targetLineDensity (N:=N) a u) (inv_nonneg.mpr V.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv] at T
  have X:precision a*v^2=1:=by dsimp [v];rw [targetWidth_inv,mul_inv_cancel₀ (prec_pos a).ne']
  have E(x:cartan N):targetLineDensity a u (v•x)=v^(2*(N.choose 2))*
      (gweight x*(weylWeight x*lineTrace (u*v) x)):=by
    unfold targetLineDensity weylWeight gweight
    rw [halfsq_scale,det_scale,trace_scale,mul_pow,←pow_mul,Nat.mul_comm (N.choose 2) 2]
    rw [show -precision a*(v^2*halfsq x)=-(precision a*v^2)*halfsq x by ring,X]
    ring
  simp only [E,integral_const_mul,volumeUnit,←integral_weylMeasure,trace_integral,targetLineVolume,smul_eq_mul,inv_pow] at T
  apply mul_left_cancel₀ (pow_ne_zero N sqtpPos.ne')
  calc
    _ = v^N*((v^N)⁻¹*(sqrtTwoPi^N*targetLine N a u)) :=by field_simp [V.ne']
    _ = _ :=by rw [←T];dsimp [v];ring
theorem normalized_moving{N:ℕ}(N0:0<N)(a:ℝ){t:ℕ→ℝ}{u:ℝ}(H:Tendsto t atTop (𝓝 u)):
    Tendsto (fun q:ℕ↦JLine N a q (t q)/(N*numerator N a q 0)) atTop
      (𝓝 (wilson N (u*targetWidth a))):=by
  have P:target N a 0≠0:=by
    rw [targetScale]
    simp only [mul_zero,pow_zero,MassRadius.step,one_mul,mul_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (targetWidth_pos a).ne') (pow_ne_zero _ (targetWidth_pos a).ne')) (partition_pos N).ne'
  have Z:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have T:=(moving_trace N a H).div ((actual_limit N a 0).const_mul (N:ℝ)) (mul_ne_zero Z P)
  have E:targetLine N a u/(N*target N a 0)=wilson N (u*targetWidth a):=by
    rw [target_line_scale,targetScale]
    simp only [mul_zero,pow_zero,MassRadius.step,one_mul,mul_one]
    unfold wilson
    field_simp [(targetWidth_pos a).ne',(partition_pos N).ne',Z]
  rw [E] at T
  exact T
#print axioms normalized_moving
end AdS5CFT4.Localization.BoundaryFlavor
