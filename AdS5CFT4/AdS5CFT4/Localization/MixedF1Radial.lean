import AdS5CFT4.Localization.MixedF1Param
/-! Evaluate the actual positive half-plane Gaussian denominator
at each strictly positive Feynman mass. The conditional integral
is computed via a true radial primitive and the previously measured
common one-dimensional Cauchy-square kernel. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.MixedF1

def radial(c z:ℝ):ℝ:=z/(z^2+c)^3
def radPrim(c z:ℝ):ℝ:= -(1:ℝ)/(4*(z^2+c)^2)
theorem radial_D{c:ℝ}(C:0<c)(z:ℝ):
    HasDerivAt (radPrim c) (radial c z) z:=by
  have A:HasDerivAt (fun u:ℝ↦u^2+c) (2*z) z:=by
    simpa using (hasDerivAt_pow 2 z).add_const c
  have H:0<z^2+c:=by positivity
  have E:=((A.pow 2).const_mul 4).inv (show 4*(z^2+c)^2≠0 by positivity)
  convert E.neg using 1
  · funext u;unfold radPrim;simp [neg_div]
  · unfold radial
    simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.pow_apply]
    field_simp [H.ne'];ring

theorem radial_top{c:ℝ}(C:0<c):Tendsto (radPrim c) atTop (𝓝 0):=by
  have E:Tendsto (fun z:ℝ↦z^2+c) atTop atTop:=(tendsto_atTop_add_const_right atTop c (tendsto_pow_atTop (by decide : 2≠0)))
  have H: Tendsto (fun z:ℝ↦4*(z^2+c)^2) atTop atTop:=
    ((tendsto_pow_atTop (by decide : 2≠0)).comp E).const_mul_atTop (by norm_num)
  unfold radPrim
  simpa [neg_div] using (tendsto_inv_atTop_zero.comp H).neg

theorem radial_i{c:ℝ}(C:0<c):IntegrableOn (radial c) (Ioi 0):=by
  apply integrableOn_Ioi_deriv_of_nonneg ((radial_D C 0).continuousAt.continuousWithinAt) (fun z _↦radial_D C z)
  · intro z Z;unfold radial;exact div_nonneg Z.le (by positivity)
  · exact radial_top C
theorem radial_actual{c:ℝ}(C:0<c):(∫z in Ioi (0:ℝ),radial c z)=1/(4*c^2):=by
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun z _↦radial_D C z) (radial_i C) (radial_top C)
  unfold radPrim at E;rw [E];norm_num <;> ring

def massive(M a z t:ℝ):ℝ:=z/(z^2+(t-a)^2+M)^3
theorem massive_inner{M:ℝ}(H:0<M)(a t:ℝ):
    (∫z in Ioi (0:ℝ),massive M a z t)=1/(4*((t-a)^2+M)^2):=by
  have C:0<(t-a)^2+M:=by positivity
  have E:∀z:ℝ,massive M a z t=radial ((t-a)^2+M) z:=by intro z;unfold massive radial;ring
  simp_rw [E];exact radial_actual C
theorem massive_inner_i{M:ℝ}(H:0<M)(a t:ℝ):IntegrableOn (fun z↦massive M a z t) (Ioi 0):=by
  have C:0<(t-a)^2+M:=by positivity
  have E:∀z:ℝ,massive M a z t=radial ((t-a)^2+M) z:=by intro z;unfold massive radial;ring
  simp_rw [E];exact radial_i C

theorem unit_two:(∫t:ℝ,CircleImageKernel.unit 2 t)=π/2:=by
  have E:=CircleImageKernel.integral_recurrence (show 1≤(1:ℝ) by norm_num)
  rw [CircleImageKernel.integer_base] at E
  norm_num at E;linarith

theorem t_integral{M:ℝ}(H:0<M)(a:ℝ):
    (∫t:ℝ,1/(4*((t-a)^2+M)^2))=π/(8*M*sqrt M):=by
  have Q:0<sqrt M:=sqrt_pos.mpr H
  have E(t:ℝ):1/(4*((t-a)^2+M)^2)=1/4*CircleImageKernel.kernel 2 (sqrt M) (t-a):=by
    unfold CircleImageKernel.kernel
    rw [sq_sqrt H.le,show (-(2:ℝ))=(-2:ℝ) from rfl,Real.rpow_neg (by positivity)]
    norm_num [Real.rpow_natCast];ring
  simp_rw [E]
  rw [integral_const_mul,integral_sub_right_eq_self,CircleImageKernel.kernel_integral 2 Q,unit_two]
  have J:(sqrt M)^(1-2*2:ℝ)=(sqrt M)^(-3:ℝ):=by norm_num
  rw [J,Real.rpow_neg Q.le]
  norm_num [Real.rpow_natCast]
  rw [pow_succ,sq_sqrt H.le];ring
theorem t_integrable{M:ℝ}(H:0<M)(a:ℝ):Integrable (fun t↦1/(4*((t-a)^2+M)^2)):=by
  have Q:0<sqrt M:=sqrt_pos.mpr H
  have E(t:ℝ):1/(4*((t-a)^2+M)^2)=1/4*CircleImageKernel.kernel 2 (sqrt M) (t-a):=by
    unfold CircleImageKernel.kernel;rw [sq_sqrt H.le,Real.rpow_neg (by positivity)]
    norm_num [Real.rpow_natCast];ring
  simp_rw [E];exact ((CircleImageKernel.kernel_integrable (p:=2) (by norm_num) Q).comp_sub_right a).const_mul _
theorem actual_halfplane{M:ℝ}(H:0<M)(a:ℝ):
    (∫t:ℝ,∫z in Ioi (0:ℝ),massive M a z t)=π/(8*M*sqrt M):=by
  simp_rw [massive_inner H a]
  exact t_integral H a
#print axioms radial_actual
#print axioms actual_halfplane
end AdS5CFT4.Localization.MixedF1
