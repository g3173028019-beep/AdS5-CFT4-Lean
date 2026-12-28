import AdS5CFT4.Gauge.ShearRealJostFlux
import AdS5CFT4.Gauge.ShearSpectralAction
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Return the optical wave to the original Lorentzian Einstein tensor
The canonical physical tensor is φ=s√s ψ, with original radial
momentum J=f φ_s/s³. No potential is fitted: the exact field
transformation recovers the independent original kinetic measure and
the same conserved absorptive flux. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set
open AdS5CFT4.Moduli.Black (lapse)
open scoped ComplexConjugate
def scale (B:Band) (t:ℝ):ℝ:=rad B t*Real.sqrt (rad B t)
def scaleT (B:Band) (t:ℝ):ℝ:=width B*(3/2)*Real.sqrt (rad B t)
def invScale (B:Band) (t:ℝ):ℝ:=1/scale B t
def mix (B:Band) (t:ℝ):ℝ:=(3/2)*(black (rad B t)*Real.sqrt (rad B t)/(rad B t)^3)
def mixT (B:Band) (t:ℝ):ℝ:=let s:=rad B t;let d:=width B;let w:=Real.sqrt s
    (3/2)*((-4*s^3*d*w+black s*(d/(2*w)))/s^3-black s*w*(3*s^2*d)/s^6)
theorem scale_pos (B:Band) (t:ℝ):0<scale B t:=by
  have p:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1
  exact mul_pos p (Real.sqrt_pos.mpr p)
theorem scale_sq (B:Band) (t:ℝ):(scale B t)^2=(rad B t)^3:=by
  unfold scale;rw [mul_pow,Real.sq_sqrt (by linarith [(rad_mem B t).1])];ring
theorem scale_d (B:Band) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):HasDerivAt (scale B) (scaleT B t) t:=by
  have s:0<rad B t:=(rad_interior B h.2).1
  have w:0<Real.sqrt (rad B t):=Real.sqrt_pos.mpr s
  have R:=rad_deriv B h
  apply (R.mul (R.sqrt s.ne')).congr_deriv
  unfold scaleT
  field_simp [w.ne']
  rw [Real.sq_sqrt s.le] <;>ring
theorem invScale_d (B:Band) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    HasDerivAt (invScale B) (-scaleT B t/(scale B t)^2) t:=by
  apply ((hasDerivAt_const t (1:ℝ)).fun_div (scale_d B h) (scale_pos B t).ne').congr_deriv
  ring
theorem mix_d (B:Band) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):HasDerivAt (mix B) (mixT B t) t:=by
  have R:=rad_deriv B h
  have s:0<rad B t:=(rad_interior B h.2).1
  have Bk:HasDerivAt (fun x=>black (rad B x)) (-4*(rad B t)^3*width B) t:=by
    apply ((R.pow 4).const_sub 1).congr_deriv;norm_num [pow_succ] <;>ring
  apply (((Bk.mul (R.sqrt s.ne')).div (R.pow 3) (pow_ne_zero _ s.ne')).const_mul (3/2:ℝ)).congr_deriv
  unfold mixT;dsimp only
  simp only [Pi.mul_apply,Pi.pow_apply];field_simp [s.ne',(Real.sqrt_pos.mpr s).ne'] <;>ring
theorem transform_identities (B:Band) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    scale B t*invScale B t=1 ∧
    (rad B t)^3*invScale B t=scale B t ∧
    scaleT B t=speed B t*(rad B t)^3*mix B t ∧
    -scaleT B t/(scale B t)^2+mix B t*speed B t=0 ∧
    invScale B t*speed B t*pot (rad B t)+mixT B t=0:=by
  have p:=rad_interior B ht.2
  have f:0<black (rad B t):=bpos ⟨p.1.le,p.2⟩
  have w:0<Real.sqrt (rad B t):=Real.sqrt_pos.mpr p.1
  have e:(Real.sqrt (rad B t))^2=rad B t:=Real.sq_sqrt p.1.le
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold invScale;field_simp [(scale_pos B t).ne']
  · unfold invScale scale;field_simp [p.1.ne',w.ne']
    rw [←e];simp only [Real.sqrt_sq_eq_abs,abs_of_pos w] <;>ring
  · unfold scaleT speed mix;field_simp [p.1.ne',f.ne'] <;>ring
  · unfold scaleT scale speed mix;field_simp [p.1.ne',w.ne',f.ne']
    rw [←e];simp only [Real.sqrt_sq_eq_abs,abs_of_pos w] <;>ring
  · unfold invScale scale speed pot mixT;dsimp only
    field_simp [p.1.ne',w.ne',f.ne']
    unfold black;rw [←e];simp only [Real.sqrt_sq_eq_abs,abs_of_pos w] <;>ring
def tensor (ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=(scale (narrow ω h) t:ℂ)*wave ω h t
def canonical (ω:ℝ) (h:0<ω) (t:ℝ):ℂ:=
    (invScale (narrow ω h) t:ℂ)*momentum ω h t+(mix (narrow ω h) t:ℂ)*wave ω h t
theorem tensor_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (tensor ω h) ((speed (narrow ω h) t*(rad (narrow ω h) t)^3:ℝ)*canonical ω h t) t:=by
  let B:=narrow ω h
  obtain ⟨_,a,b,_,_⟩:=transform_identities B ht
  apply (((scale_d B ht).ofReal_comp).mul (wave_d h ht)).congr_deriv
  unfold canonical;change _=(↑(speed B t*rad B t^3):ℂ)*(↑(invScale B t)*momentum ω h t+↑(mix B t)*wave ω h t)
  have a':(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast a
  have b':(scaleT B t:ℂ)=(speed B t:ℂ)*(rad B t:ℂ)^3*(mix B t:ℂ):=by exact_mod_cast b
  push_cast;rw [b'];linear_combination -((speed B t:ℂ)*momentum ω h t)*a'
theorem canonical_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (canonical ω h) (-(ω:ℂ)^2*(speed (narrow ω h) t:ℂ)*tensor ω h t/(rad (narrow ω h) t:ℂ)^3) t:=by
  let B:=narrow ω h
  obtain ⟨_,a,_,b,c⟩:=transform_identities B ht
  apply ((((invScale_d B ht).ofReal_comp).mul (momentum_d h ht)).add
      (((mix_d B ht).ofReal_comp).mul (wave_d h ht))).congr_deriv
  have aa:(rad B t:ℂ)^3*(invScale B t:ℂ)=(scale B t:ℂ):=by exact_mod_cast a
  have bb:-(scaleT B t:ℂ)/(scale B t:ℂ)^2+(mix B t:ℂ)*(speed B t:ℂ)=0:=by exact_mod_cast b
  have cc:(invScale B t:ℂ)*(speed B t:ℂ)*(pot (rad B t):ℂ)+(mixT B t:ℂ)=0:=by exact_mod_cast c
  unfold tensor;push_cast
  have r:(rad B t:ℂ)≠0:=ofReal_ne_zero.mpr (rad_interior B ht.2).1.ne'
  have s:(scale B t:ℂ)≠0:=ofReal_ne_zero.mpr (scale_pos B t).ne'
  change -(scaleT B t:ℂ)/(scale B t:ℂ)^2*momentum ω h t+
      (invScale B t:ℂ)*((speed B t:ℂ)*((pot (rad B t):ℂ)-(ω:ℂ)^2)*wave ω h t)+
      ((mixT B t:ℂ)*wave ω h t+(mix B t:ℂ)*((speed B t:ℂ)*momentum ω h t))=_
  have v:(invScale B t:ℂ)=(scale B t:ℂ)/(rad B t:ℂ)^3:=(eq_div_iff (pow_ne_zero _ r)).mpr (by linear_combination aa)
  calc
    _= -(ω:ℂ)^2*(speed B t:ℂ)*(invScale B t:ℂ)*wave ω h t:=by
      linear_combination momentum ω h t*bb+wave ω h t*cc
    _=_:=by rw [v];ring
theorem canonical_flux {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    (conj (tensor ω h t)*canonical ω h t).im=ω:=by
  have e:=flux_constant h ht
  let B:=narrow ω h
  have a:(scale B t*invScale B t:ℝ)=1:=by unfold invScale;field_simp [(scale_pos B t).ne']
  unfold tensor canonical
  change (conj (↑(scale B t)*wave ω h t)*(↑(invScale B t)*momentum ω h t+↑(mix B t)*wave ω h t)).im=_
  simp [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  unfold flux at e
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im] at e
  linear_combination (norm:=ring) e+
      ((wave ω h t).re*(momentum ω h t).im-(wave ω h t).im*(momentum ω h t).re)*a
def lorentzDensity (L H Ω r D A:ℝ):=(r/L)^3*(lapse L H r*D^2-Ω^2/lapse L H r*A^2)
theorem original_units {L H Ω s:ℝ} (hl:0<L) (hh:0<H) (hs:s∈Ioo (0:ℝ) 1) (A D:ℝ):
    H/s^2*lorentzDensity L H Ω (H/s) (-(s^2/H)*D) A=
      H^4/L^5*(black s/s^3*D^2-(Ω*L^2/H)^2/(black s*s^3)*A^2):=by
  have f:0<black s:=bpos ⟨hs.1.le,hs.2⟩
  have e:lapse L H (H/s)=(H/s)^2/L^2*black s:=by
    unfold lapse black;field_simp [hh.ne',hl.ne',hs.1.ne'] <;>ring
  unfold lorentzDensity;rw [e];field_simp [hh.ne',hl.ne',hs.1.ne',f.ne'] <;>ring
#print axioms transform_identities
#print axioms tensor_d
#print axioms canonical_d
#print axioms canonical_flux
#print axioms original_units
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

