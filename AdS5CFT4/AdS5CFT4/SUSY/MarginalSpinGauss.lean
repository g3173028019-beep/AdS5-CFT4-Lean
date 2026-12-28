import AdS5CFT4.SUSY.MarginalDescendantIterate
import AdS5CFT4.SUSY.GaussEquation
/-! Actual unequal-external Dolan–Osborn seeds for the radial
marginal OPE (a,M,M,a). Upper shifts are both s=(4−Δ_a)/2.
Real h>0 avoids lower poles even for terminating upper
parameters. The Pochhammer coefficients are the literal Gauss
function coefficients, not independently assigned weights. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter MarginalDescendant Blocks
open scoped Topology ENNReal

def coeff(h s:ℝ)(n:ℕ):ℝ:=rise (h+s) n^2/(rise (2*h) n*(n.factorial:ℝ))
lemma coeff_nonneg{h:ℝ}(hh:0<h)(s:ℝ)(n:ℕ):0≤coeff h s n:=by
 unfold coeff
 positivity [rise_pos (show 0<2*h by positivity) n]
lemma coeff_zero(h s:ℝ):coeff h s 0=1:=by simp [coeff,rise]
lemma coeff_step{h:ℝ}(hh:0<h)(s:ℝ)(n:ℕ):
 coeff h s (n+1)=(h+s+n)^2/(((n:ℝ)+1)*(2*h+n))*coeff h s n:=by
 unfold coeff
 rw [rise_succ,rise_succ,Nat.factorial_succ]
 push_cast
 field_simp [(rise_pos (show 0<2*h by positivity) n).ne',
    (show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n)] <;>ring
lemma regular_h{h:ℝ}(hh:0<h):Regular (2*(h:ℂ)):=by
 intro n H
 have E:=congrArg Complex.re H
 simp [Complex.mul_re] at E
 linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma gaussian_coeff{h:ℝ}(hh:0<h)(s:ℝ)(n:ℕ):
 (coeff h s n:ℂ)=(gauss (h+s:ℝ) (h+s:ℝ) (2*(h:ℂ))).coeff n:=by
 induction n with
 | zero=>norm_num [coeff,rise,gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]
 | succ n ih=>
   have E:=gauss_step ((h+s:ℝ):ℂ) (h+s:ℝ) (2*(h:ℂ)) (regular_h hh) n
   have N:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
   rw [coeff_step hh s n]
   simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat,ih]
   push_cast at E
   rw [div_mul_eq_mul_div,div_eq_iff (mul_ne_zero N (regular_h hh n))]
   linear_combination -E

def gaussRealSeries(h s r:ℝ):ℝ:=∑'n:ℕ,coeff h s n*r^n
lemma actual_mixedGauss_sum{h:ℝ}(hh:0<h)(s:ℝ){z:ℂ}(hz:‖z‖<1):
 HasSum (fun n:ℕ=>(coeff h s n:ℂ)*z^n) ((gauss (h+s:ℝ) (h+s:ℝ) (2*h)).sum z):=by
 have H:‖z‖ₑ<1:=ENNReal.coe_lt_coe.mpr hz
 have P:=powers (gauss (h+s:ℝ) (h+s:ℝ) (2*(h:ℂ)))
    (H.trans_le (gauss_radius _ _ _ (regular_h hh)))
 simpa only [gaussian_coeff hh s,mul_comm] using P

lemma actual_mixedGauss_real_summable{h:ℝ}(hh:0<h)(s:ℝ){r:ℝ}(hr:0≤r)(hr1:r<1):
 Summable (fun n:ℕ=>coeff h s n*r^n):=by
 have R:‖(r:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
 have H:=Complex.reCLM.hasSum (actual_mixedGauss_sum hh s R)
 simpa only [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.reCLM_apply,Complex.ofReal_re] using H.summable

#print axioms gaussian_coeff
#print axioms actual_mixedGauss_sum
#print axioms actual_mixedGauss_real_summable
end AdS5CFT4.SUSY.MarginalSpin
