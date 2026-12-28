import AdS5CFT4.SUSY.LorentzInversionBinomial

/-! Exact integrated collinear Gauss kernel by positive
series. This evaluates a genuine absolutely integrable
logit pullback of the original crossed-identity integral.
The required condition is a,b>0 and a+b=h. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open Real MeasureTheory
open PositiveBlock

def gaussDensity(k:ℕ)(a b x:ℝ):ℝ:=rho a b x*series (height k) (sigmoid x)
def gaussTerm(k:ℕ)(a b:ℝ)(n:ℕ)(x:ℝ):ℝ:=coeff (height k) n*rho (a+n) b x
def totalMass(k:ℕ)(a b:ℝ):ℝ:=
 (betaMass (height k) b/betaMass (height k) (height k))*betaMass a b

lemma height_pos(k:ℕ):0<height k:=by unfold height;positivity

lemma gauss_term_pos(k:ℕ)(a b:ℝ)(n:ℕ)(x:ℝ):0≤gaussTerm k a b n x:=
 (mul_pos (coeff_pos (height_pos k) n) (rho_pos _ _ x)).le

lemma gauss_hasSum(k:ℕ)(a b x:ℝ):
 HasSum (fun n=>gaussTerm k a b n x) (gaussDensity k a b x):=by
 have P:=sigmoid_pos x
 have H:=(real_sum (height_pos k) P.le (sigmoid_lt_one x)).mul_left (rho a b x)
 unfold gaussDensity
 apply H.congr_fun
 intro n
 unfold gaussTerm rho
 rw [rpow_add P,rpow_natCast]
 ring

lemma gauss_integral_terms(k:ℕ){a b:ℝ}(ha:0<a)(hb:0<b)(ab:a+b=height k):
 HasSum (fun n=>coeff (height k) n*betaMass (a+n) b) (totalMass k a b):=by
 have H:=(integrated_binomial k ha hb).mul_left
  (betaMass (height k) b/betaMass (height k) (height k))
 unfold totalMass
 apply H.congr_fun
 intro n
 rw [integrated_gauss_term k n ha hb ab]
 ring

theorem gauss_mass(k:ℕ){a b:ℝ}(ha:0<a)(hb:0<b)(ab:a+b=height k):
 (∫x,gaussDensity k a b x)=totalMass k a b:=by
 have I(n:ℕ):Integrable (gaussTerm k a b n):=
  (rho_int (by positivity :0<a+(n:ℝ)) hb).const_mul _
 have M(n:ℕ):(∫x,gaussTerm k a b n x)=coeff (height k) n*betaMass (a+n) b:=by
  unfold gaussTerm;rw [integral_const_mul,rho_mass (by positivity) hb]
 have H:=gauss_integral_terms k ha hb ab
 have N:Summable (fun n:ℕ=>∫x,‖gaussTerm k a b n x‖):=by
  apply H.summable.congr
  intro n
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (gauss_term_pos k a b n _),M]
 have E:=hasSum_integral_of_summable_integral_norm I N
 simp_rw [(gauss_hasSum k a b _).tsum_eq,M] at E
 exact E.unique H

theorem gauss_density_integrable(k:ℕ){a b:ℝ}(ha:0<a)(hb:0<b)(ab:a+b=height k):
 Integrable (gaussDensity k a b):=by
 apply Integrable.of_integral_ne_zero
 rw [gauss_mass k ha hb ab]
 exact (mul_pos (div_pos (beta_pos (height_pos k) hb) (beta_pos (height_pos k) (height_pos k)))
   (beta_pos ha hb)).ne'

theorem gauss_mass_gamma(k:ℕ){a b:ℝ}(ha:0<a)(hb:0<b)(ab:a+b=height k):
 totalMass k a b=
 Gamma (2*height k)*(Gamma b)^2*Gamma a/
  ((Gamma (height k))^2*Gamma (height k+b)):=by
 have hp:=height_pos k
 unfold totalMass betaMass
 rw [ab,show height k+height k=2*height k by ring]
 field_simp [(Gamma_pos_of_pos hp).ne',(Gamma_pos_of_pos (by positivity :0<2*height k)).ne',
   (Gamma_pos_of_pos (by positivity:0<height k+b)).ne'] <;>ring

#print axioms gauss_hasSum
#print axioms gauss_mass
#print axioms gauss_density_integrable
#print axioms gauss_mass_gamma
end AdS5CFT4.SUSY.LorentzInversion
