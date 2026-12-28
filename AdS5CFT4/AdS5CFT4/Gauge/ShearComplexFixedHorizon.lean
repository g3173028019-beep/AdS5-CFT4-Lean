import AdS5CFT4.Gauge.ShearComplexJostTransform
/-! The physical canonical equations for any fixed-band continuous horizon
Volterra mode with the genuine integral law. This allows parameters to vary
without changing coordinates or a chosen adaptive cutoff. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont)
open scoped Topology
structure FixedJost (q:ℂ) where
  pos:0<q.re
  band:Band
  U:S
  law:∀t∈Icc (0:ℝ) 1,extn U t=1+scatterC q band U t
def fixedEnvelope {q:ℂ} (M:FixedJost q) (t:ℝ):ℂ:=extn M.U t
def fixedPrime {q:ℂ} (M:FixedJost q) (t:ℝ):ℂ:=-growTailC q M.band M.U t
theorem fixedEnvelope_d {q:ℂ} (M:FixedJost q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fixedEnvelope M) ((speed M.band t:ℂ)*fixedPrime M t) t:=by
  let B:=M.band
  let U:=M.U
  have J:=growTailC_d M.pos B U ht
  have F:=tail_d (t:=t) (amp_cont B U).measurable (amp_bound B U) (amp_cont B U).continuousAt
  have N:HasDerivAt (fun x=>tail (amp B U) x-growTailC q B U x)
      (-(2*q*(speed B t:ℂ))*growTailC q B U t) t:=by
    apply (F.sub J).congr_deriv;ring
  have Z:=((N.div_const (2*q)).const_add 1)
  have Z':HasDerivAt (fun x=>1+scatterC q B U x) ((speed B t:ℂ)*fixedPrime M t) t:=by
    apply Z.congr_deriv
    unfold fixedPrime;change _=(speed B t:ℂ)*(-growTailC q B U t)
    field_simp [q_ne M.pos] <;>ring
  apply Z'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact M.law x (Ioo_subset_Icc_self hx)
theorem fixedPrime_d {q:ℂ} (M:FixedJost q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fixedPrime M) ((speed M.band t:ℂ)*((pot (rad M.band t):ℂ)*fixedEnvelope M t+2*q*fixedPrime M t)) t:=by
  let B:=M.band
  let U:=M.U
  apply (growTailC_d M.pos B U ht).neg.congr_deriv
  unfold fixedPrime fixedEnvelope amp
  change _=(speed B t:ℂ)*((pot (rad B t):ℂ)*extn U t+2*q*(-growTailC q B U t))
  rw [density_optical B ht];unfold speed;push_cast;ring
def fixedWave {q:ℂ} (M:FixedJost q) (t:ℝ):ℂ:=halfDC q M.band t*fixedEnvelope M t
def fixedMomentum {q:ℂ} (M:FixedJost q) (t:ℝ):ℂ:=
  halfDC q M.band t*(-q*fixedEnvelope M t+fixedPrime M t)
theorem fixedWave_d {q:ℂ} (M:FixedJost q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fixedWave M) ((speed M.band t:ℂ)*fixedMomentum M t) t:=by
  apply ((halfDC_d q M.band ht).mul (fixedEnvelope_d M ht)).congr_deriv
  unfold fixedMomentum;ring
theorem fixedMomentum_d {q:ℂ} (M:FixedJost q) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fixedMomentum M) ((speed M.band t:ℂ)*((pot (rad M.band t):ℂ)+q^2)*fixedWave M t) t:=by
  apply ((halfDC_d q M.band ht).mul (((fixedEnvelope_d M ht).const_mul (-q)).add (fixedPrime_d M ht))).congr_deriv
  unfold fixedWave;simp only [Pi.add_apply];ring
def fixedTensor {ω:ℂ} (M:FixedJost ω) (t:ℝ):ℂ:=(scale M.band t:ℂ)*fixedWave M t
def fixedCanonical {ω:ℂ} (M:FixedJost ω) (t:ℝ):ℂ:=
    (invScale M.band t:ℂ)*fixedMomentum M t+(mix M.band t:ℂ)*fixedWave M t
theorem fixedTensor_d {ω:ℂ} (M:FixedJost ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fixedTensor M) ((speed M.band t*(rad M.band t)^3:ℝ)*fixedCanonical M t) t:=by
  let B:=M.band
  obtain ⟨_,a,b,_,_⟩:=transform_identities B ht
  apply (((scale_d B ht).ofReal_comp).mul (fixedWave_d M ht)).congr_deriv
  unfold fixedCanonical;change _=(↑(speed B t*rad B t^3):ℂ)*(↑(invScale B t)*fixedMomentum M t+↑(mix B t)*fixedWave M t)
  have a':(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast a
  have b':(scaleT B t:ℂ)=(speed B t:ℂ)*(rad B t:ℂ)^3*(mix B t:ℂ):=by exact_mod_cast b
  push_cast;rw [b'];linear_combination -((speed B t:ℂ)*fixedMomentum M t)*a'
theorem fixedCanonical_d {ω:ℂ} (M:FixedJost ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fixedCanonical M) (ω^2*(speed M.band t:ℂ)*fixedTensor M t/(rad M.band t:ℂ)^3) t:=by
  let B:=M.band
  obtain ⟨_,a,_,b,c⟩:=transform_identities B ht
  apply ((((invScale_d B ht).ofReal_comp).mul (fixedMomentum_d M ht)).add
      (((mix_d B ht).ofReal_comp).mul (fixedWave_d M ht))).congr_deriv
  have aa:(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast a
  have bb:-(scaleT B t:ℂ)/(scale B t:ℂ)^2+(mix B t:ℂ)*(speed B t:ℂ)=0:=by exact_mod_cast b
  have cc:(invScale B t:ℂ)*(speed B t:ℂ)*(pot (rad B t):ℂ)+(mixT B t:ℂ)=0:=by exact_mod_cast c
  unfold fixedTensor;push_cast
  have r:(rad B t:ℂ)≠0:=ofReal_ne_zero.mpr (rad_interior B ht.2).1.ne'
  have s:(scale B t:ℂ)≠0:=ofReal_ne_zero.mpr (scale_pos B t).ne'
  change -(scaleT B t:ℂ)/(scale B t:ℂ)^2*fixedMomentum M t+
      (invScale B t:ℂ)*((speed B t:ℂ)*((pot (rad B t):ℂ)+ω^2)*fixedWave M t)+
      ((mixT B t:ℂ)*fixedWave M t+(mix B t:ℂ)*((speed B t:ℂ)*fixedMomentum M t))=_
  have v:(invScale B t:ℂ)=(scale B t:ℂ)/(rad B t:ℂ)^3:=(eq_div_iff (pow_ne_zero _ r)).mpr (by linear_combination aa)
  calc
    _= ω^2*(speed B t:ℂ)*(invScale B t:ℂ)*fixedWave M t:=by
      linear_combination fixedMomentum M t*bb+fixedWave M t*cc
    _=_:=by rw [v];ring
#print axioms fixedTensor_d
#print axioms fixedCanonical_d
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
