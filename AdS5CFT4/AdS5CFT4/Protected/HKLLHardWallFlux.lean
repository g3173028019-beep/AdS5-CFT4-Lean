import AdS5CFT4.Protected.HKLLHardWallPositive

/-! Exact diagonal hard-wall norm from a radial scaling
Wronskian. It depends on the physical derivative at the
wall, not on an assumed Bessel zero normalization.
No infinite-volume asymptotic distribution is invoked. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Set MeasureTheory
open scoped Topology

def wallFlux(d:ℝ)(a:FourierMode)(z:ℝ):ℝ:=
  z⁻¹^2*(realPrime d a z^2+a.q*realMode d a z^2)-
    4*z⁻¹^3*realMode d a z*realPrime d a z-
    d*(d-4)*z⁻¹^4*realMode d a z^2
lemma inv_pow_jet(n:ℕ)(z:ℝ)(hz:0<z):
    HasDerivAt (fun t:ℝ=>t⁻¹^(n+1)) (-(n+1:ℕ)*(z⁻¹^(n+2))) z:=by
  have H:HasDerivAt (fun y:ℝ=>y⁻¹) (-z⁻¹^2) z:=by
    convert (hasDerivAt_id z).inv hz.ne' using 1
    · rfl
    · simp [div_eq_mul_inv,inv_pow]
  convert H.pow (n+1) using 1
  push_cast
  rw [show z⁻¹^(n+2)=z⁻¹^n*z⁻¹^2 by rw [pow_add]]
  ring
lemma wallFlux_jet(d:ℝ)(hd:3<d)(a:FourierMode)(z:ℝ)(hz:0<z):
    HasDerivAt (wallFlux d a) (2*a.q*pairWeight d a a z) z:=by
  have A:=real_jet d hd a z hz
  have B:=real_second_jet d hd a z hz
  have W2:=inv_pow_jet 1 z hz
  have W3:=inv_pow_jet 2 z hz
  have W4:=inv_pow_jet 3 z hz
  have H:=(W2.mul ((B.pow 2).add ((A.pow 2).const_mul a.q))).sub
    (((W3.const_mul 4).mul A).mul B) |>.sub ((W4.const_mul (d*(d-4))).mul (A.pow 2))
  convert H using 1
  · ext y;rfl
  · have AA:realSecond d a z=(3*z*realPrime d a z-(a.q*z^2-d*(d-4))*realMode d a z)/z^2:=by
      apply (eq_div_iff (pow_ne_zero _ hz.ne')).2
      linarith [real_mode_ODE d hd a z hz]
    simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply]
    norm_num
    rw [AA,pairWeight]
    field_simp [hz.ne']
    ring
lemma power_pair(n:ℕ)(z r s:ℝ)(hz:0<z):
    z⁻¹^n*z^r*z^s=z^(r+s-(n:ℝ)):=by
  have N:z⁻¹^n=z^(-(n:ℝ)):=by rw [Real.rpow_neg hz.le,Real.rpow_natCast,inv_pow]
  rw [N,←Real.rpow_add hz,←Real.rpow_add hz]
  congr 1;ring
lemma wallFlux_shape(d:ℝ)(a:FourierMode)(z:ℝ)(hz:0<z):
    wallFlux d a z=z^(2*d-4)*(slopeAmp d a z^2-4*amp d a z*slopeAmp d a z-
      d*(d-4)*amp d a z^2)+a.q*z^(2*d-2)*amp d a z^2:=by
  rw [wallFlux,actual_amp,actual_slope d a z hz]
  calc _=(z⁻¹^2*z^(d-1)*z^(d-1))*slopeAmp d a z^2+
        a.q*(z⁻¹^2*z^d*z^d)*amp d a z^2-
        4*(z⁻¹^3*z^d*z^(d-1))*amp d a z*slopeAmp d a z-
        d*(d-4)*(z⁻¹^4*z^d*z^d)*amp d a z^2:=by ring
       _=_:=by
        rw [power_pair 2 z (d-1) (d-1) hz,power_pair 2 z d d hz,
          power_pair 3 z d (d-1) hz,power_pair 4 z d d hz]
        push_cast
        rw [show d-1+(d-1)-2=2*d-4 by ring,show d+d-2=2*d-2 by ring,
          show d+(d-1)-3=2*d-4 by ring,show d+d-4=2*d-4 by ring]
        ring
lemma wallFlux_cont(d:ℝ)(hd:3<d)(a:FourierMode):ContinuousOn (wallFlux d a) (Ici 0):=by
  have C:Continuous (fun z:ℝ=>z^(2*d-4)*(slopeAmp d a z^2-4*amp d a z*slopeAmp d a z-
      d*(d-4)*amp d a z^2)+a.q*z^(2*d-2)*amp d a z^2):=by
    have A:=amp_cont d hd a
    have B:=slope_cont d hd a
    exact ((Real.continuous_rpow_const (show 0≤2*d-4 by linarith)).mul
      (((B.pow 2).sub ((A.const_mul 4).mul B)).sub ((A.pow 2).const_mul (d*(d-4))))).add
      (((Real.continuous_rpow_const (show 0≤2*d-2 by linarith)).const_mul a.q).mul (A.pow 2))
  refine C.continuousOn.congr ?_
  intro z hz
  by_cases H:z=0
  · subst z;simp [wallFlux,Real.zero_rpow (show 2*d-4≠0 by linarith),Real.zero_rpow (show 2*d-2≠0 by linarith)]
  · exact wallFlux_shape d a z (lt_of_le_of_ne hz (Ne.symm H))
theorem exact_radial_wall_flux(d:ℝ)(hd:3<d)(a:FourierMode)(R:ℝ)(hR:0<R)(HA:realMode d a R=0):
    2*a.q*(∫z in 0..R,pairWeight d a a z)=R⁻¹^2*realPrime d a R^2:=by
  have C:ContinuousOn (wallFlux d a) (Icc 0 R):=(wallFlux_cont d hd a).mono fun z hz=>hz.1
  have I:=((interval_weight_L1 d hd a a 0 R le_rfl hR.le).const_mul (2*a.q))
  rw [←intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le C (fun z hz=>wallFlux_jet d hd a z hz.1) I]
  simp [wallFlux,HA]
theorem wall_eigenvalue_nonnegative(d:ℝ)(hd:3<d)(a:FourierMode)(R:ℝ)(hR:0<R)(HA:realMode d a R=0):
    0≤a.q:=by
  have E:=exact_radial_wall_flux d hd a R hR HA
  have H:=true_radial_norm_positive d hd a R hR
  have P:0≤R⁻¹^2*realPrime d a R^2:=by positivity
  by_contra! X
  have N:2*a.q*(∫z in 0..R,pairWeight d a a z)<0:=mul_neg_of_neg_of_pos (by linarith) H
  linarith
theorem exact_wall_norm(d:ℝ)(hd:3<d)(a:FourierMode)(R:ℝ)(hR:0<R)(HA:realMode d a R=0)(hq:0<a.q):
    (∫z in 0..R,pairWeight d a a z)=realPrime d a R^2/(2*a.q*R^2):=by
  apply (eq_div_iff (by positivity : 2*a.q*R^2≠0)).2
  have E:=exact_radial_wall_flux d hd a R hR HA
  have J:=congrArg (fun x:ℝ=>R^2*x) E
  field_simp [hR.ne'] at J
  linear_combination J
#print axioms wallFlux_jet
#print axioms exact_radial_wall_flux
#print axioms exact_wall_norm
end AdS5CFT4.Protected.HKLL
