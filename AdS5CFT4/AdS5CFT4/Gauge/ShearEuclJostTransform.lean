import AdS5CFT4.Gauge.ShearEuclJostEquation
import AdS5CFT4.Gauge.ShearRealJostTransform
/-! Genuine Euclidean canonical row, using the same optical-to-tensor
transformation identities already proved from the original action. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set RealFrequency
def tensorE (ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=(scale (narrow ω h) t:ℂ)*waveE ω h t
def canonicalE (ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=
    (invScale (narrow ω h) t:ℂ)*momentumE ω h t+(mix (narrow ω h) t:ℂ)*waveE ω h t
theorem tensorE_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (tensorE ω h) ((speed (narrow ω h) t*(rad (narrow ω h) t)^3:ℝ)*canonicalE ω h t) t:=by
  let B:=narrow ω h
  obtain ⟨_,a,b,_,_⟩:=transform_identities B ht
  apply (((scale_d B ht).ofReal_comp).mul (waveE_d h ht)).congr_deriv
  unfold canonicalE;change _=(↑(speed B t*rad B t^3):ℂ)*(↑(invScale B t)*momentumE ω h t+↑(mix B t)*waveE ω h t)
  have a':(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast a
  have b':(scaleT B t:ℂ)=(speed B t:ℂ)*(rad B t:ℂ)^3*(mix B t:ℂ):=by exact_mod_cast b
  push_cast;rw [b'];linear_combination -((speed B t:ℂ)*momentumE ω h t)*a'
theorem canonicalE_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (canonicalE ω h) ((ω:ℂ)^2*(speed (narrow ω h) t:ℂ)*tensorE ω h t/(rad (narrow ω h) t:ℂ)^3) t:=by
  let B:=narrow ω h
  obtain ⟨_,a,_,b,c⟩:=transform_identities B ht
  apply ((((invScale_d B ht).ofReal_comp).mul (momentumE_d h ht)).add
      (((mix_d B ht).ofReal_comp).mul (waveE_d h ht))).congr_deriv
  have aa:(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast a
  have bb:-(scaleT B t:ℂ)/(scale B t:ℂ)^2+(mix B t:ℂ)*(speed B t:ℂ)=0:=by exact_mod_cast b
  have cc:(invScale B t:ℂ)*(speed B t:ℂ)*(pot (rad B t):ℂ)+(mixT B t:ℂ)=0:=by exact_mod_cast c
  unfold tensorE;push_cast
  have r:(rad B t:ℂ)≠0:=ofReal_ne_zero.mpr (rad_interior B ht.2).1.ne'
  have s:(scale B t:ℂ)≠0:=ofReal_ne_zero.mpr (scale_pos B t).ne'
  change -(scaleT B t:ℂ)/(scale B t:ℂ)^2*momentumE ω h t+
      (invScale B t:ℂ)*((speed B t:ℂ)*((pot (rad B t):ℂ)+(ω:ℂ)^2)*waveE ω h t)+
      ((mixT B t:ℂ)*waveE ω h t+(mix B t:ℂ)*((speed B t:ℂ)*momentumE ω h t))=_
  have v:(invScale B t:ℂ)=(scale B t:ℂ)/(rad B t:ℂ)^3:=(eq_div_iff (pow_ne_zero _ r)).mpr (by linear_combination aa)
  calc
    _= (ω:ℂ)^2*(speed B t:ℂ)*(invScale B t:ℂ)*waveE ω h t:=by
      linear_combination momentumE ω h t*bb+waveE ω h t*cc
    _=_:=by rw [v];ring
#print axioms tensorE_d
#print axioms canonicalE_d
end AdS5CFT4.Gauge.ShearSpectral.Euclidean
