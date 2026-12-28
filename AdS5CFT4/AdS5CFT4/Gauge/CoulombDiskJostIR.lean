import AdS5CFT4.Gauge.CoulombDiskJostEquation
/-! Actual outgoing/incoming choice at the singular interior
in the selected continuum: time factor e^(−iωt_boundary),
radial incoming phase e^(+2ipkz) into increasing z. The
normalized interior amplitude tends to one and its radial
derivative tends to zero by the actual Gauss analytic jet. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real Set Filter
open scoped Topology ComplexConjugate
def phase(κ p z:ℝ):ℂ:=exp (2*(κ:ℂ)*(p:ℂ)*I*(z:ℂ))
def realPref(s:ℝ):ℂ:=exp (-(Real.log (1-s):ℂ)/2)
def amp(p s:ℝ):ℂ:=realPref s*H p s
def ampD(p s:ℝ):ℂ:=realPref s*(H1 p s+H p s/(2*(1-(s:ℂ))))
theorem actual_amp_jet(p:ℝ){s:ℝ}(sl: -1<s)(su:s<1):HasDerivAt (amp p) (ampD p s) s:=by
  have J:=actual_H_jet p sl su
  have E:=(((hasDerivAt_id' s).const_sub (1:ℝ)).log (sub_ne_zero.mpr su.ne')).ofReal_comp
  have A:HasDerivAt realPref (realPref s/(2*(1-(s:ℂ)))) s:=by
    apply ((E.neg.div_const 2).cexp).congr_deriv
    unfold realPref
    simp only [Pi.neg_apply]
    push_cast
    field_simp [show (1-(s:ℂ))≠0 by exact_mod_cast sub_ne_zero.mpr su.ne'] <;>ring
  apply (A.fun_mul J.1).congr_deriv
  unfold ampD
  ring
theorem actual_amp0(p:ℝ):amp p 0=1:=by simp [amp,realPref,H_normalization]
theorem actual_phase_jet(κ p z:ℝ):HasDerivAt (phase κ p) (phase κ p z*(2*(κ:ℂ)*(p:ℂ)*I)) z:=by
  apply ((((hasDerivAt_id' z).ofReal_comp).const_mul (2*(κ:ℂ)*(p:ℂ)*I)).cexp).congr_deriv
  unfold phase
  norm_num
theorem phase_unit(κ p z:ℝ):conj (phase κ p z)*phase κ p z=1:=by
  unfold phase
  rw [←Complex.exp_conj,←Complex.exp_add]
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul]
  rw [show -(2*(κ:ℂ)*(p:ℂ)*I*(z:ℂ))+2*(κ:ℂ)*(p:ℂ)*I*(z:ℂ)=0 by ring,Complex.exp_zero]
theorem actual_jost_factor(κ p z:ℝ):
    jost κ p z=phase κ p z*amp p (compactCoord κ z):=by
  unfold jost compactField prefactor phase amp realPref α
  rw [show Real.log (compactCoord κ z)= -4*κ*z by unfold compactCoord;rw [Real.log_exp]]
  push_cast
  rw [show -(p:ℂ)*I/2*(-4*↑κ*↑z)=2*(κ:ℂ)*(p:ℂ)*I*(z:ℂ) by ring]
  rw [sub_eq_add_neg,Complex.exp_add]
  ring
theorem actual_jostD_factor {κ z:ℝ}(kp:0<κ)(zp:0<z)(p:ℝ):
    jostD κ p z=phase κ p z*(2*(κ:ℂ)*(p:ℂ)*I*amp p (compactCoord κ z)+
      ampD p (compactCoord κ z)*(-4*(κ:ℂ)*(compactCoord κ z:ℂ))):=by
  have U:=actual_amp_jet p (by linarith [compactCoord_pos κ z]) (compactCoord_lt kp zp)
  have S:=compactCoord_jet κ z
  have P:=((actual_phase_jet κ p z).fun_mul (U.scomp z S))
  have E:(fun t=>jost κ p t)=(fun t=>phase κ p t*amp p (compactCoord κ t)):=funext (actual_jost_factor κ p)
  simp only [Function.comp_def] at P
  rw [←E] at P
  have J:= (actual_jost_jets kp zp p).1.unique P
  rw [J]
  push_cast
  simp
  ring
theorem actual_compact_IR {κ:ℝ}(kp:0<κ):Tendsto (compactCoord κ) atTop (𝓝 0):=by
  unfold compactCoord
  have X:Tendsto (fun z:ℝ=>4*κ*z) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos (by positivity:0<4*κ)).mpr tendsto_id
  have Y:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp X)
  apply Y.congr;intro z;change Real.exp (-(4*κ*z))=Real.exp (-4*κ*z);congr 1 <;>ring
theorem actual_amp_IR {κ:ℝ}(kp:0<κ)(p:ℝ):
    Tendsto (fun z=>amp p (compactCoord κ z)) atTop (𝓝 1)∧
    Tendsto (fun z=>ampD p (compactCoord κ z)*(-4*(κ:ℂ)*(compactCoord κ z:ℂ))) atTop (𝓝 0):=by
  have S:=actual_compact_IR kp
  have A:ContinuousAt (amp p) 0:=(actual_amp_jet p (by norm_num) (by norm_num)).continuousAt
  have H:ContinuousAt (H p) 0:=(actual_H_jet p (by norm_num) (by norm_num)).1.continuousAt
  have H1C:ContinuousAt (H1 p) 0:=(actual_H_jet p (by norm_num) (by norm_num)).2.1.continuousAt
  have R:ContinuousAt realPref 0:=by unfold realPref;fun_prop (disch:=norm_num)
  have C:ContinuousAt (ampD p) 0:=by
    unfold ampD
    exact R.mul (H1C.add (H.div (by fun_prop) (by norm_num)))
  have U:Tendsto (fun z=>amp p (compactCoord κ z)) atTop (𝓝 (amp p 0)):=A.tendsto.comp S
  rw [actual_amp0] at U
  have D0:Tendsto (fun z=>(compactCoord κ z:ℂ)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp S
  have J:= (C.tendsto.comp S).mul (D0.const_mul (-4*(κ:ℂ)))
  exact ⟨U,by simpa only [Function.comp_def,mul_zero] using J⟩
def schrFlux(κ p z:ℝ):ℝ:=(conj (jost κ p z)*jostD κ p z).im
theorem actual_IR_flux {κ:ℝ}(kp:0<κ)(p:ℝ):Tendsto (schrFlux κ p) atTop (𝓝 (2*κ*p)):=by
  obtain ⟨A,B⟩:=actual_amp_IR kp p
  have C:=Complex.continuous_conj.continuousAt.tendsto.comp A
  have U:=C.mul ((A.const_mul (2*(κ:ℂ)*(p:ℂ)*I)).add B)
  simp only [map_one,mul_one,add_zero,one_mul] at U
  have J:Tendsto (fun z=>(conj (amp p (compactCoord κ z))*
      (2*(κ:ℂ)*(p:ℂ)*I*amp p (compactCoord κ z)+ampD p (compactCoord κ z)*(-4*(κ:ℂ)*(compactCoord κ z:ℂ)))).im)
    atTop (𝓝 (2*κ*p)):=by
    simpa [Function.comp_def,Complex.mul_im,Complex.mul_re] using Complex.continuous_im.continuousAt.tendsto.comp U
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z zp
  unfold schrFlux
  rw [actual_jost_factor,actual_jostD_factor kp zp p,map_mul]
  have E:conj (phase κ p z)*conj (amp p (compactCoord κ z))*(phase κ p z*
      (2*(κ:ℂ)*(p:ℂ)*I*amp p (compactCoord κ z)+ampD p (compactCoord κ z)*(-4*(κ:ℂ)*(compactCoord κ z:ℂ))))=
      conj (phase κ p z)*phase κ p z*(conj (amp p (compactCoord κ z))*
       (2*(κ:ℂ)*(p:ℂ)*I*amp p (compactCoord κ z)+ampD p (compactCoord κ z)*(-4*(κ:ℂ)*(compactCoord κ z:ℂ)))):=by ring
  rw [E,phase_unit,one_mul]
#print axioms actual_jost_factor
#print axioms actual_jostD_factor
#print axioms actual_IR_flux
end AdS5CFT4.Gauge.CoulombDiskJost
