import AdS5CFT4.Moduli.KKWeylSpectralMoment
import AdS5CFT4.Moduli.KKWeylField
/-! Euler anomaly from the genuine continuous spectral integral for a
single transverse AdS5 field. Physical input: AdS5 trace measure and
determinant normalization of arXiv:1410.3273 Eq. (3.2) (standard
quantization a⁺ = −â/2). We integrate its literal three positive
moments in the common convergence strip, then differentiate the
explicit Gamma continuation at zero. No use of a tabulated final
a coefficient to fix a spectral integral. Δ=2 is a threshold limit,
not an assertion that the initial spectral integral converges there. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKWeyl
open Real MeasureTheory Set Filter
open scoped Topology BigOperators

private lemma gammaHalfSq : Gamma (1/2:ℝ)^2=π:=by
  rw [Gamma_one_half_eq,sq_sqrt pi_pos.le]

private lemma gneg1 : Gamma (-(1/2):ℝ)= -2*Gamma (1/2:ℝ):=by
  have h:=Gamma_add_one (show (-1/2:ℝ)≠0 by norm_num)
  norm_num at h
  linarith

private lemma gneg3 : Gamma (-(3/2):ℝ)=4*Gamma (1/2:ℝ)/3:=by
  have h:=Gamma_add_one (show (-3/2:ℝ)≠0 by norm_num)
  norm_num at h
  rw [gneg1] at h
  linarith

private lemma gneg5 : Gamma (-(5/2):ℝ)= -8*Gamma (1/2:ℝ)/15:=by
  have h:=Gamma_add_one (show (-5/2:ℝ)≠0 by norm_num)
  norm_num at h
  rw [gneg3] at h
  linarith

private lemma gpos3 : Gamma (3/2:ℝ)=Gamma (1/2:ℝ)/2:=by
  have h:=Gamma_add_one (show (1/2:ℝ)≠0 by norm_num)
  norm_num at h
  linarith

private lemma gpos5 : Gamma (5/2:ℝ)=3*Gamma (1/2:ℝ)/4:=by
  have h:=Gamma_add_one (show (3/2:ℝ)≠0 by norm_num)
  norm_num at h
  rw [gpos3] at h
  linarith

private lemma halfPower {x:ℝ}(xp:0<x)(n:ℕ):
    (x^2)^(half n)=x^(2*n+1):=by
  rw [←rpow_two,←rpow_mul xp.le,←rpow_natCast]
  congr 1
  unfold half
  push_cast
  ring

theorem moment0_deriv {x:ℝ}(xp:0<x):
    HasDerivAt (continuedMoment x 0) (-π*x) 0:=by
  convert continued_moment_derivative xp 0 using 1
  unfold regularFactor
  rw [sub_zero,halfPower xp,show half 0=1/2 by norm_num [half],zero_sub,gneg1]
  norm_num [Gamma_one]
  rw [←gammaHalfSq]
  ring

theorem moment1_deriv {x:ℝ}(xp:0<x):
    HasDerivAt (continuedMoment x 1) (π*x^3/3) 0:=by
  convert continued_moment_derivative xp 1 using 1
  unfold regularFactor
  rw [sub_zero,halfPower xp,show half 1=3/2 by norm_num [half],zero_sub,gneg3,gpos3]
  norm_num [Gamma_one]
  rw [←gammaHalfSq]
  ring

theorem moment2_deriv {x:ℝ}(xp:0<x):
    HasDerivAt (continuedMoment x 2) (-π*x^5/5) 0:=by
  convert continued_moment_derivative xp 2 using 1
  unfold regularFactor
  rw [sub_zero,halfPower xp,show half 2=5/2 by norm_num [half],zero_sub,gneg5,gpos5]
  norm_num [Gamma_one]
  rw [←gammaHalfSq]
  ring

/-- In terms of d,e=2j+1 these are j_L−j_R and j_L+j_R+1. -/
def alpha (d e:ℕ):ℝ:=((d:ℝ)-(e:ℝ))/2
def beta (d e:ℕ):ℝ:=((d:ℝ)+(e:ℝ))/2

def literalSpectral (x:ℝ)(d e:ℕ)(s:ℝ):ℝ:=
  ∫ t in Ioi 0,(t^2+alpha d e^2)*(t^2+beta d e^2)*(t^2+x^2)^(-s)

def spectralContinued (x:ℝ)(d e:ℕ)(s:ℝ):ℝ:=
  continuedMoment x 2 s+(alpha d e^2+beta d e^2)*continuedMoment x 1 s+
    alpha d e^2*beta d e^2*continuedMoment x 0 s

theorem physical_strip {x s:ℝ}(xp:0<x)(d e:ℕ)(hs:5/2<s):
    spectralContinued x d e s=literalSpectral x d e s:=by
  let A:=alpha d e^2+beta d e^2
  let B:=alpha d e^2*beta d e^2
  have h0:half 0<s:=by norm_num [half];linarith
  have h1:half 1<s:=by norm_num [half];linarith
  have h2:half 2<s:=by norm_num [half];linarith
  have i0:= (moment_integrable xp 0 h0).const_mul B
  have i1:= (moment_integrable xp 1 h1).const_mul A
  have i2:= moment_integrable xp 2 h2
  change continuedMoment x 2 s+A*continuedMoment x 1 s+B*continuedMoment x 0 s=_
  rw [continuation_matches_strip xp 2 h2,continuation_matches_strip xp 1 h1,
    continuation_matches_strip xp 0 h0]
  unfold spectralMoment literalSpectral
  rw [←integral_const_mul,←integral_add i2 i1,←integral_const_mul]
  have h:=(integral_add (i2.add i1) i0).symm
  simp only [Pi.add_apply] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  norm_num [A,B]
  <;> ring

def anomalyZeta (x:ℝ)(d e:ℕ)(s:ℝ):ℝ:=
  -(spinTrace d e:ℝ)/(96*π)*spectralContinued x d e s

def aPolynomial (x:ℝ)(d e:ℕ):ℝ:=
  (spinTrace d e:ℝ)*x*(48*x^4-40*((d:ℝ)^2+(e:ℝ)^2)*x^2+
    15*((d:ℝ)^2-(e:ℝ)^2)^2)/23040

theorem actual_a_spectral_derivative {x:ℝ}(xp:0<x)(d e:ℕ):
    HasDerivAt (anomalyZeta x d e) (aPolynomial x d e) 0:=by
  have h:=(((moment2_deriv xp).add ((moment1_deriv xp).const_mul
    (alpha d e^2+beta d e^2))).add ((moment0_deriv xp).const_mul
    (alpha d e^2*beta d e^2))).const_mul (-(spinTrace d e:ℝ)/(96*π))
  convert h using 1
  · rfl
  · unfold aPolynomial alpha beta
    field_simp [pi_ne_zero]
    <;> ring

theorem actual_a_matches_field (x:ℚ)(xp:0<x)(d e:ℕ):
    HasDerivAt (anomalyZeta (x:ℝ) d e) ((aPlus x d e:ℚ):ℝ) 0:=by
  convert actual_a_spectral_derivative (show 0<(x:ℝ) by exact_mod_cast xp) d e using 1
  unfold aPlus aPolynomial
  push_cast
  ring

theorem bf_threshold_continuous (d e:ℕ):
    Tendsto (fun x:ℝ=>aPolynomial x d e) (𝓝[>] 0) (𝓝 0):=by
  have h:Continuous (fun x:ℝ=>aPolynomial x d e):=by unfold aPolynomial;fun_prop
  have h0:aPolynomial 0 d e=0:=by simp [aPolynomial]
  have h' := (h.continuousAt (x:=0)).tendsto
  rw [h0] at h'
  exact h'.mono_left nhdsWithin_le_nhds

#print axioms physical_strip
#print axioms actual_a_matches_field
#print axioms bf_threshold_continuous
end AdS5CFT4.Moduli.KKWeyl
