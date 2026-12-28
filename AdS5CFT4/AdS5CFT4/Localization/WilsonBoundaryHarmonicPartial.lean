import Mathlib
/-! Actual charge-ordered sine-harmonic partial sums in the L=0
mirror correction. This series is not absolutely summable in general:
we do not misuse Lean's unordered tsum for the oscillatory piece. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Finset
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

def wave(t:ℝ):ℂ:= -Complex.exp (I*(t:ℂ))
def harmonic(a:ℕ)(φ:ℝ):ℝ:=(-1:ℝ)^a*Real.sin (a*φ)/a
def harmonicPartial(N:ℕ)(φ:ℝ):ℝ:=∑n∈Finset.range N,harmonic (n+1) φ

lemma wave_norm(t:ℝ):‖wave t‖=1:=by
  unfold wave
  rw [norm_neg,Complex.norm_exp]
  simp [Complex.mul_re]
lemma wave_ne_one {t:ℝ}(T:0≤t)(U:t<π):wave t≠1:=by
  intro H
  have E:=congrArg Complex.re H
  have C':-Real.cos t=1:=by simpa [wave,Complex.exp_re,Complex.mul_re,Complex.mul_im] using E
  have C:Real.cos t=-1:=by linarith
  have W:Real.cos π<Real.cos t:=Real.strictAntiOn_cos ⟨T,U.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ U
  rw [Real.cos_pi,C] at W
  exact lt_irrefl _ W

lemma wave_pow(a:ℕ)(t:ℝ):wave t^a=(-1:ℂ)^a*Complex.exp (I*((a:ℝ)*t:ℝ)):=by
  unfold wave
  rw [←neg_one_mul,mul_pow,←Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma wave_re(a:ℕ)(t:ℝ):(wave t^a).re=(-1:ℝ)^a*Real.cos (a*t):=by
  rw [wave_pow,show (-1:ℂ)^a=(↑((-1:ℝ)^a):ℂ) by norm_cast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  simp

lemma harmonic_deriv(a:ℕ)(A:0<a)(t:ℝ):HasDerivAt (harmonic a) (wave t^a).re t:=by
  have D:HasDerivAt (fun u:ℝ=>a*u) (a:ℝ) t:=by simpa using (hasDerivAt_id t).const_mul (a:ℝ)
  have H:=((Real.hasDerivAt_sin ((a:ℝ)*t)).comp t D).const_mul ((-1:ℝ)^a)
  unfold harmonic
  convert H.div_const (a:ℝ) using 1
  · rfl
  · rw [wave_re]
    have A':(a:ℝ)≠0:=by exact_mod_cast A.ne'
    field_simp [A'] <;> ring

lemma harmonicPartial_deriv(N:ℕ)(t:ℝ):
    HasDerivAt (harmonicPartial N) ((∑n∈Finset.range N,wave t^(n+1)).re) t:=by
  unfold harmonicPartial
  rw [Complex.re_sum]
  exact HasDerivAt.fun_sum (fun n _=>harmonic_deriv _ (Nat.succ_pos n) t)
lemma harmonic_zero(N:ℕ):harmonicPartial N 0=0:=by simp [harmonicPartial,harmonic]
lemma harmonic_integral(N:ℕ)(φ:ℝ):
    harmonicPartial N φ=∫t in (0:ℝ)..φ,(∑n∈Finset.range N,wave t^(n+1)).re:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>harmonicPartial_deriv N t)
    (by apply Continuous.intervalIntegrable;apply Complex.continuous_re.comp;exact continuous_finsetSum _ (fun n _=>by unfold wave;fun_prop)),
    harmonic_zero,sub_zero]

lemma geometric_wave(N:ℕ){t:ℝ}(H:wave t≠1):
    ∑n∈Finset.range N,wave t^(n+1)=wave t/(1-wave t)-wave t^(N+1)/(1-wave t):=by
  have N':1-wave t≠0:=sub_ne_zero.mpr H.symm
  calc
    _=wave t*(∑n∈Finset.range N,wave t^n):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro n _;rw [pow_succ,mul_comm]
    _=wave t*((wave t^N-1)/(wave t-1)):=by rw [geom_sum_eq H]
    _=_:=by field_simp [H,sub_ne_zero.mpr H,N'];rw [pow_succ];ring

lemma real_wave_fraction {t:ℝ}(H:wave t≠1):
    (wave t/(1-wave t)).re= -1/2:=by
  let b:=wave t
  have B:‖b‖=1:=wave_norm _
  have K:conj b=b⁻¹:=(Complex.inv_eq_conj B).symm
  have N:b≠0:=by intro E;rw [E,norm_zero] at B;norm_num at B
  have D:1-b≠0:=sub_ne_zero.mpr H.symm
  have E:(b/(1-b))+conj (b/(1-b))= -1:=by
    rw [map_div₀,map_sub,map_one,K]
    have J:1-b⁻¹≠0:=by
      intro X
      have U:=sub_eq_zero.mp X
      exact H (inv_eq_one.mp U.symm)
    have D':b-1≠0:=sub_ne_zero.mpr H
    field_simp [N,D,D',J,H,show (-1:ℂ)+b≠0 by simpa [add_comm,sub_eq_add_neg] using D'] <;> ring
  have R:=congrArg Complex.re E
  simp only [Complex.add_re,Complex.conj_re,Complex.neg_re,Complex.one_re] at R
  change (b/(1-b)).re=_
  linarith

lemma harmonic_partial_split {φ:ℝ}(P:0<φ)(Q:φ<π)(N:ℕ):
    harmonicPartial N φ= -φ/2-(∫t in (0:ℝ)..φ,(wave t^(N+1)/(1-wave t)).re):=by
  rw [harmonic_integral]
  have E:∀t∈uIcc (0:ℝ) φ,(∑n∈Finset.range N,wave t^(n+1)).re= -1/2-(wave t^(N+1)/(1-wave t)).re:=by
    intro t T
    rw [uIcc_of_le P.le] at T
    have H:=wave_ne_one T.1 (T.2.trans_lt Q)
    rw [geometric_wave N H,Complex.sub_re,real_wave_fraction H]
  rw [intervalIntegral.integral_congr E,intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  · exact intervalIntegrable_const
  · apply ContinuousOn.intervalIntegrable
    apply Complex.continuous_re.comp_continuousOn
    have C:Continuous wave:=by unfold wave;fun_prop
    exact (C.pow _).continuousOn.div ((continuous_const.sub C).continuousOn)
      (fun t T=>by rw [uIcc_of_le P.le] at T;exact sub_ne_zero.mpr (wave_ne_one T.1 (T.2.trans_lt Q)).symm)

#print axioms harmonic_partial_split
end AdS5CFT4.Localization.BoundaryDressing
