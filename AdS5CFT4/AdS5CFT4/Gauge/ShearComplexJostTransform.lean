import AdS5CFT4.Gauge.ShearComplexJostEquation
import AdS5CFT4.Gauge.ShearRealJostTransform
/-! Genuine complex damped canonical row, using the same optical-to-tensor
transformation identities already proved from the original action. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set RealFrequency
def tensorC (ω:ℂ) (h:0<ω.re) (t:ℝ):ℂ:=(scale (cBand ω h) t:ℂ)*waveC ω h t
def canonicalC (ω:ℂ) (h:0<ω.re) (t:ℝ):ℂ:=
    (invScale (cBand ω h) t:ℂ)*momentumC ω h t+(mix (cBand ω h) t:ℂ)*waveC ω h t
theorem tensorC_d {ω:ℂ} (h:0<ω.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (tensorC ω h) ((speed (cBand ω h) t*(rad (cBand ω h) t)^3:ℝ)*canonicalC ω h t) t:=by
  let B:=cBand ω h
  obtain ⟨_,a,b,_,_⟩:=transform_identities B ht
  apply (((scale_d B ht).ofReal_comp).mul (waveC_d h ht)).congr_deriv
  unfold canonicalC;change _=(↑(speed B t*rad B t^3):ℂ)*(↑(invScale B t)*momentumC ω h t+↑(mix B t)*waveC ω h t)
  have a':(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast a
  have b':(scaleT B t:ℂ)=(speed B t:ℂ)*(rad B t:ℂ)^3*(mix B t:ℂ):=by exact_mod_cast b
  push_cast;rw [b'];linear_combination -((speed B t:ℂ)*momentumC ω h t)*a'
theorem canonicalC_d {ω:ℂ} (h:0<ω.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (canonicalC ω h) (ω^2*(speed (cBand ω h) t:ℂ)*tensorC ω h t/(rad (cBand ω h) t:ℂ)^3) t:=by
  let B:=cBand ω h
  obtain ⟨_,a,_,b,c⟩:=transform_identities B ht
  apply ((((invScale_d B ht).ofReal_comp).mul (momentumC_d h ht)).add
      (((mix_d B ht).ofReal_comp).mul (waveC_d h ht))).congr_deriv
  have aa:(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast a
  have bb:-(scaleT B t:ℂ)/(scale B t:ℂ)^2+(mix B t:ℂ)*(speed B t:ℂ)=0:=by exact_mod_cast b
  have cc:(invScale B t:ℂ)*(speed B t:ℂ)*(pot (rad B t):ℂ)+(mixT B t:ℂ)=0:=by exact_mod_cast c
  unfold tensorC;push_cast
  have r:(rad B t:ℂ)≠0:=ofReal_ne_zero.mpr (rad_interior B ht.2).1.ne'
  have s:(scale B t:ℂ)≠0:=ofReal_ne_zero.mpr (scale_pos B t).ne'
  change -(scaleT B t:ℂ)/(scale B t:ℂ)^2*momentumC ω h t+
      (invScale B t:ℂ)*((speed B t:ℂ)*((pot (rad B t):ℂ)+ω^2)*waveC ω h t)+
      ((mixT B t:ℂ)*waveC ω h t+(mix B t:ℂ)*((speed B t:ℂ)*momentumC ω h t))=_
  have v:(invScale B t:ℂ)=(scale B t:ℂ)/(rad B t:ℂ)^3:=(eq_div_iff (pow_ne_zero _ r)).mpr (by linear_combination aa)
  calc
    _= ω^2*(speed B t:ℂ)*(invScale B t:ℂ)*waveC ω h t:=by
      linear_combination momentumC ω h t*bb+waveC ω h t*cc
    _=_:=by rw [v];ring
#print axioms tensorC_d
#print axioms canonicalC_d
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
