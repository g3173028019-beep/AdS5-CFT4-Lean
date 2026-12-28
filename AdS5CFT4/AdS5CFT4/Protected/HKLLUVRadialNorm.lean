import AdS5CFT4.Protected.HKLLKGCurrent

/-! Removing the genuine UV cutoff in the selected normalizable
mode overlap. The extracted amplitude and radial derivative
amplitude are continuous all the way to zero by the actual
compact integral derivative; no asymptotic Bessel bound is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Complex Set Filter MeasureTheory
open scoped Topology

def amp(d:ℝ)(a:FourierMode)(z:ℝ):ℝ:=(normalizer d*waveDef d a.v 0 z).re
def slopeAmp(d:ℝ)(a:FourierMode)(z:ℝ):ℝ:=
  (normalizer d*((d:ℂ)*waveDef d a.v 0 z+(z:ℂ)*waveDef d a.v 1 z)).re
lemma wave_cont(d:ℝ)(hd:3<d)(a:FourierMode)(j:ℕ):
    Continuous (fun z:ℝ=>waveDef d a.v j (z:ℂ)):=continuous_iff_continuousAt.mpr fun z=>
      (actual_wave_deriv d hd a.v j (z:ℂ)).comp_ofReal.continuousAt
lemma amp_cont(d:ℝ)(hd:3<d)(a:FourierMode):Continuous (amp d a):=
  Complex.continuous_re.comp (continuous_const.mul (wave_cont d hd a 0))
lemma slope_cont(d:ℝ)(hd:3<d)(a:FourierMode):Continuous (slopeAmp d a):=
  Complex.continuous_re.comp (continuous_const.mul
    ((continuous_const.mul (wave_cont d hd a 0)).add (Complex.continuous_ofReal.mul (wave_cont d hd a 1))))
lemma amp_zero(d:ℝ)(hd:3<d)(a:FourierMode):amp d a 0=1:=by
  have H:normalizer d*waveDef d a.v 0 0=1:=by
    rw [wave_at_zero d hd,normalizer]
    have A:(Real.Gamma (d-1):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos (by linarith:0<d-1)).ne'
    have B:(Real.Gamma (d-3):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos (by linarith:0<d-3)).ne'
    have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    field_simp [A,B,P]
  simpa [amp] using congrArg Complex.re H
lemma slope_zero(d:ℝ)(hd:3<d)(a:FourierMode):slopeAmp d a 0=d:=by
  have H:=amp_zero d hd a
  simpa [slopeAmp,amp,Complex.mul_re,mul_comm,mul_left_comm,mul_assoc] using congrArg (fun x:ℝ=>d*x) H
lemma actual_amp(d:ℝ)(a:FourierMode)(z:ℝ):realMode d a z=z^d*amp d a z:=by
  unfold realMode smear amp
  rw [mul_comm (normalizer d),mul_assoc,Complex.mul_re]
  simp
lemma actual_slope(d:ℝ)(a:FourierMode)(z:ℝ)(hz:0<z):realPrime d a z=z^(d-1)*slopeAmp d a z:=by
  have E:z*z^(d-1)=z^d:=by
    calc _=z^(1:ℝ)*z^(d-1):=by simp
         _=_:=by rw [←Real.rpow_add hz];congr 1;ring
  unfold realPrime smearPrime slopeAmp
  rw [←E]
  push_cast
  have J:normalizer d*((d:ℂ)*↑(z^(d-1))*waveDef d a.v 0 z+
      (z:ℂ)*↑(z^(d-1))*waveDef d a.v 1 z)=
      ↑(z^(d-1))*(normalizer d*((d:ℂ)*waveDef d a.v 0 z+(z:ℂ)*waveDef d a.v 1 z)):=by ring
  rw [J,Complex.mul_re]
  simp
lemma uv_power(z r s:ℝ)(hz:0<z):
    z⁻¹^3*z^r*z^s=z^(r+s-3):=by
  have N:z⁻¹^3=z^(-3:ℝ):=by rw [Real.rpow_neg hz.le,show z^(3:ℝ)=z^3 by norm_num,inv_pow]
  rw [N,←Real.rpow_add hz,←Real.rpow_add hz]
  congr 1;ring
lemma pair_shape(d:ℝ)(a b:FourierMode)(z:ℝ)(hz:0<z):
    pairWeight d a b z=z^(2*d-3)*amp d a z*amp d b z:=by
  rw [pairWeight,actual_amp,actual_amp]
  calc _=(z⁻¹^3*z^d*z^d)*amp d a z*amp d b z:=by ring
       _=_:=by rw [uv_power z d d hz,show d+d-3=2*d-3 by ring]
lemma wronskian_shape(d:ℝ)(a b:FourierMode)(z:ℝ)(hz:0<z):
    wronskian d a b z=z^(2*d-4)*(slopeAmp d a z*amp d b z-amp d a z*slopeAmp d b z):=by
  rw [wronskian,actual_amp,actual_amp,actual_slope d a z hz,actual_slope d b z hz]
  calc _=(z⁻¹^3*z^(d-1)*z^d)*(slopeAmp d a z*amp d b z-amp d a z*slopeAmp d b z):=by ring
       _=_:=by rw [uv_power z (d-1) d hz,show d-1+d-3=2*d-4 by ring]
lemma pair_continuous_UV(d:ℝ)(hd:3<d)(a b:FourierMode):
    ContinuousOn (pairWeight d a b) (Ici 0):=by
  have C:Continuous (fun z:ℝ=>z^(2*d-3)*amp d a z*amp d b z):=
    ((Real.continuous_rpow_const (show 0≤2*d-3 by linarith)).mul (amp_cont d hd a)).mul (amp_cont d hd b)
  refine C.continuousOn.congr ?_
  intro z hz
  by_cases H:z=0
  · subst z;simp [pairWeight,Real.zero_rpow (show 2*d-3≠0 by linarith)]
  · exact pair_shape d a b z (lt_of_le_of_ne hz (Ne.symm H))
lemma w_continuous_UV(d:ℝ)(hd:3<d)(a b:FourierMode):
    ContinuousOn (wronskian d a b) (Ici 0):=by
  have C:Continuous (fun z:ℝ=>z^(2*d-4)*(slopeAmp d a z*amp d b z-amp d a z*slopeAmp d b z)):=
    (Real.continuous_rpow_const (show 0≤2*d-4 by linarith)).mul
      (((slope_cont d hd a).mul (amp_cont d hd b)).sub ((amp_cont d hd a).mul (slope_cont d hd b)))
  refine C.continuousOn.congr ?_
  intro z hz
  by_cases H:z=0
  · subst z;simp [wronskian,Real.zero_rpow (show 2*d-4≠0 by linarith)]
  · exact wronskian_shape d a b z (lt_of_le_of_ne hz (Ne.symm H))
theorem true_UV_overlap(d:ℝ)(hd:3<d)(a b:FourierMode)(R:ℝ)(hR:0<R):
    (b.q-a.q)*(∫z in 0..R,pairWeight d a b z)=wronskian d a b R:=by
  have C:ContinuousOn (fun z=> (b.q-a.q)*pairWeight d a b z) (uIcc 0 R):=by
    rw [uIcc_of_le hR.le]
    exact (continuousOn_const.mul (pair_continuous_UV d hd a b)).mono fun z hz=>hz.1
  have W:ContinuousOn (wronskian d a b) (Icc 0 R):=
    (w_continuous_UV d hd a b).mono fun z hz=>hz.1
  rw [←intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le W
      (fun z hz=>wronskian_jet d hd a b z hz.1) C.intervalIntegrable]
  simp [wronskian]
theorem true_hard_wall_orthogonal(d:ℝ)(hd:3<d)(a b:FourierMode)(R:ℝ)(hR:0<R)
    (hq:a.q≠b.q)(HA:realMode d a R=0)(HB:realMode d b R=0):
    (∫z in 0..R,pairWeight d a b z)=0:=by
  have H:=true_UV_overlap d hd a b R hR
  simp [wronskian,HA,HB] at H
  exact H.resolve_left (sub_ne_zero.mpr (Ne.symm hq))
#print axioms pair_continuous_UV
#print axioms true_UV_overlap
#print axioms true_hard_wall_orthogonal
end AdS5CFT4.Protected.HKLL
