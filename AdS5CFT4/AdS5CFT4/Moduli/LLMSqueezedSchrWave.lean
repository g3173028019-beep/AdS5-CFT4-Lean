import AdS5CFT4.Localization.AnnularHermiteMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! Actual Schrödinger oscillator wave functions in dimensionless
coordinate x=√2 q, p=−i√2∂x. Hermite Gaussian mathematics is reused;
this is not the physical S4 localization eigenvalue ensemble.
The Lebesgue-normalized oscillator orbitals carry genuine derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Squeezed
open AdS5CFT4.Localization AdS5CFT4.Localization.Annular
open MeasureTheory Real ProbabilityTheory Polynomial Finset
open scoped NNReal

def orb(n:ℕ)(x:ℝ):ℝ:=JointHermite.orbital n x

def weight(x:ℝ):ℝ:=sqrt (1/sqrt (2*π))*exp (-x^2/4)
def wave(n:ℕ)(x:ℝ):ℝ:=weight x*orb n x

theorem weight_square(x:ℝ):weight x^2=gaussianPDFReal 0 1 x:=by
  unfold weight gaussianPDFReal
  simp only [mul_pow,sq_sqrt (by positivity:0≤1/sqrt (2*π)),←exp_nat_mul,NNReal.coe_one,mul_one,sub_zero]
  have E:(↑(2:ℕ):ℝ)*(-x^2/4)= -x^2/2:=by norm_num;ring
  rw [E, one_div]

theorem weighted_pair(n m:ℕ)(x:ℝ):wave n x*wave m x=gaussianPDFReal 0 1 x*(orb n x*orb m x):=by
  unfold wave
  calc _=weight x^2*(orb n x*orb m x):=by ring
       _=_:=by rw [weight_square]

theorem wave_gram(n m:ℕ):(∫x:ℝ,wave n x*wave m x)=if n=m then 1 else 0:=by
  have E:=entry_zero 1 n m
  simp only [entry,pow_zero,one_mul] at E
  rw [stdGaussian,integral_gaussianReal_eq_integral_smul (by norm_num:(1:ℝ≥0)≠0)] at E
  simpa only [weighted_pair,smul_eq_mul,orb] using E

theorem wave_pair_int(n m:ℕ):Integrable (fun x:ℝ=>wave n x*wave m x) volume:=by
  have E:Integrable (fun x:ℝ=>orb n x*orb m x) stdGaussian:=by
    simpa only [pow_zero,one_mul,orb] using entry_integrable 1 0 n m
  rw [stdGaussian,gaussianReal_of_var_ne_zero _ (by norm_num:(1:ℝ≥0)≠0),
    integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
      (ae_of_all _ fun _=>gaussianPDF_lt_top)] at E
  apply E.congr
  filter_upwards with x
  rw [weighted_pair,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),smul_eq_mul]

theorem weight_jet(x:ℝ):HasDerivAt weight (-x/2*weight x) x:=by
  have J:=(((hasDerivAt_pow 2 x).neg.div_const 4).exp).const_mul (sqrt (1/sqrt (2*π)))
  apply J.congr_deriv
  unfold weight;simp only [Pi.neg_apply];ring

theorem orb_jet(n:ℕ)(x:ℝ):HasDerivAt (orb n) (sqrt (n:ℝ)*orb (n-1) x) x:=by
  cases n with
  | zero=>
    have H:orb 0=fun _:ℝ=>1:=by funext x;simp [orb,JointHermite.orbital,WilsonMultiplicative.hfun,hermiteR_zero]
    rw [H]
    simpa using hasDerivAt_const x (1:ℝ)
  | succ n=>
    have J:=((hermiteR (n+1)).hasDerivAt x).div_const (sqrt ((n+1).factorial:ℝ))
    apply J.congr_deriv
    rw [hermiteR_lower]
    unfold orb JointHermite.orbital WilsonMultiplicative.hfun
    rw [show n.succ-1=n by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,sqrt_mul (by positivity)]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_succ]
    field_simp [show sqrt ((n:ℝ)+1)≠0 by positivity,show sqrt (n.factorial:ℝ)≠0 by positivity]
    rw [sq_sqrt (by positivity:(0:ℝ)≤(n:ℝ)+1)]
    ring

theorem wave_position_ladder(n:ℕ)(x:ℝ):
    x*wave n x=sqrt ((n:ℝ)+1)*wave (n+1) x+sqrt (n:ℝ)*wave (n-1) x:=by
  have J:=orbital_ladder n x
  change x*orb n x=sqrt ((n:ℝ)+1)*orb (n+1) x+sqrt (n:ℝ)*orb (n-1) x at J
  unfold wave
  linear_combination (weight x)*J

def dwave(n:ℕ)(x:ℝ):ℝ:=
  (sqrt (n:ℝ)*wave (n-1) x-sqrt ((n:ℝ)+1)*wave (n+1) x)/2

theorem wave_jet(n:ℕ)(x:ℝ):HasDerivAt (wave n) (dwave n x) x:=by
  have J:HasDerivAt (wave n) ((-x/2*weight x)*orb n x+weight x*(sqrt (n:ℝ)*orb (n-1) x)) x:=
    (weight_jet x).mul (orb_jet n x)
  apply J.congr_deriv
  unfold dwave
  have E:=wave_position_ladder n x
  unfold wave at E ⊢
  linear_combination -E/2

#print axioms wave_gram
#print axioms wave_pair_int
#print axioms wave_jet
end AdS5CFT4.Moduli.LLM.Squeezed
