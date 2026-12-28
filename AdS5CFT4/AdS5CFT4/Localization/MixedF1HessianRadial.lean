import AdS5CFT4.Localization.MixedF1Radial
/-! Hessian term's genuine positive repeated denominator integral.
The independent radial primitive includes both terms required by the
z³ numerator; no boundary delta prescription is invoked. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.MixedF1

def radial4(c z:ℝ):ℝ:=z^3/(z^2+c)^5
def primRad4(c z:ℝ):ℝ:= -1/(6*(z^2+c)^3)+c/(8*(z^2+c)^4)
theorem rad4_D{c:ℝ}(C:0<c)(z:ℝ):HasDerivAt (primRad4 c) (radial4 c z) z:=by
  have D:HasDerivAt (fun u:ℝ↦u^2+c) (2*z) z:=by simpa using (hasDerivAt_pow 2 z).add_const c
  have H:0<z^2+c:=by positivity
  have P:=((hasDerivAt_const z (-1:ℝ)).div ((D.pow 3).const_mul 6) (show 6*(z^2+c)^3≠0 by positivity))
  have Q:=((hasDerivAt_const z c).div ((D.pow 4).const_mul 8) (show 8*(z^2+c)^4≠0 by positivity))
  convert P.add Q using 1
  · rfl
  · unfold radial4
    simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.pow_apply,zero_mul,zero_sub]
    field_simp [H.ne'];ring
theorem rad4_top{c:ℝ}(C:0<c):Tendsto (primRad4 c) atTop (𝓝 0):=by
  have E:Tendsto (fun z:ℝ↦z^2+c) atTop atTop:=(tendsto_atTop_add_const_right atTop c (tendsto_pow_atTop (by decide : 2≠0)))
  have K(n:ℕ)(N:n≠0)(a:ℝ)(A:0<a):Tendsto (fun z:ℝ↦a*(z^2+c)^n) atTop atTop:=((tendsto_pow_atTop N).comp E).const_mul_atTop A
  have P: Tendsto (fun z:ℝ↦ -1/(6*(z^2+c)^3)) atTop (𝓝 0):= by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (K 3 (by decide) 6 (by norm_num))).const_mul (-1:ℝ)
  have Q:Tendsto (fun z:ℝ↦c/(8*(z^2+c)^4)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (K 4 (by decide) 8 (by norm_num))).const_mul c
  convert P.add Q using 1
  · funext z;unfold primRad4;ring
  · simp
theorem rad4_i{c:ℝ}(C:0<c):IntegrableOn (radial4 c) (Ioi 0):=by
  apply integrableOn_Ioi_deriv_of_nonneg ((rad4_D C 0).continuousAt.continuousWithinAt) (fun z _↦rad4_D C z)
  · intro z Z;unfold radial4;exact div_nonneg (pow_nonneg Z.le _) (by positivity)
  · exact rad4_top C
theorem rad4_actual{c:ℝ}(C:0<c):(∫z in Ioi (0:ℝ),radial4 c z)=1/(24*c^3):=by
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun z _↦rad4_D C z) (rad4_i C) (rad4_top C)
  rw [E];simp [primRad4]
  field_simp [C.ne'];ring

def massive4(M a z t:ℝ):ℝ:=z^3/(z^2+(t-a)^2+M)^5
theorem massive4_inner{M:ℝ}(H:0<M)(a t:ℝ):
    (∫z in Ioi (0:ℝ),massive4 M a z t)=1/(24*((t-a)^2+M)^3):=by
  have C:0<(t-a)^2+M:=by positivity
  have E:∀z:ℝ,massive4 M a z t=radial4 ((t-a)^2+M) z:=by intro z;unfold massive4 radial4;ring
  simp_rw [E];exact rad4_actual C
theorem massive4_inner_i{M:ℝ}(H:0<M)(a t:ℝ):IntegrableOn (fun z↦massive4 M a z t) (Ioi 0):=by
  have C:0<(t-a)^2+M:=by positivity
  have E:∀z:ℝ,massive4 M a z t=radial4 ((t-a)^2+M) z:=by intro z;unfold massive4 radial4;ring
  simp_rw [E];exact rad4_i C
theorem unit_three:(∫t:ℝ,CircleImageKernel.unit 3 t)=3*π/8:=by
  have E:=CircleImageKernel.integral_recurrence (show 1≤(2:ℝ) by norm_num)
  rw [unit_two] at E
  norm_num at E;linarith
theorem t4_integral{M:ℝ}(H:0<M)(a:ℝ):
    (∫t:ℝ,1/(24*((t-a)^2+M)^3))=π/(64*M^2*sqrt M):=by
  have Q:0<sqrt M:=sqrt_pos.mpr H
  have E(t:ℝ):1/(24*((t-a)^2+M)^3)=1/24*CircleImageKernel.kernel 3 (sqrt M) (t-a):=by
    unfold CircleImageKernel.kernel
    rw [sq_sqrt H.le,Real.rpow_neg (by positivity)]
    norm_num [Real.rpow_natCast];ring
  simp_rw [E]
  rw [integral_const_mul,integral_sub_right_eq_self,CircleImageKernel.kernel_integral 3 Q,unit_three]
  have J:(sqrt M)^(1-2*3:ℝ)=(sqrt M)^(-5:ℝ):=by norm_num
  rw [J,Real.rpow_neg Q.le]
  norm_num [Real.rpow_natCast]
  rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,sq_sqrt H.le];ring
theorem t4_integrable{M:ℝ}(H:0<M)(a:ℝ):Integrable (fun t↦1/(24*((t-a)^2+M)^3)):=by
  have Q:0<sqrt M:=sqrt_pos.mpr H
  have E(t:ℝ):1/(24*((t-a)^2+M)^3)=1/24*CircleImageKernel.kernel 3 (sqrt M) (t-a):=by
    unfold CircleImageKernel.kernel;rw [sq_sqrt H.le,Real.rpow_neg (by positivity)]
    norm_num [Real.rpow_natCast];ring
  simp_rw [E];exact ((CircleImageKernel.kernel_integrable (p:=3) (by norm_num) Q).comp_sub_right a).const_mul _
#print axioms rad4_actual
#print axioms t4_integral
end AdS5CFT4.Localization.MixedF1
