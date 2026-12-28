import AdS5CFT4.SUSY.LightconeRealGaussCoeff
import AdS5CFT4.SUSY.LightconeCrossingLimit
import AdS5CFT4.SUSY.DolanOsborn
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! True noninteger identical-external Gauss seed at the crossed edge.
The actual harmonic coefficient upper bound gives logarithmic growth,
which disappears after multiplication by every positive external power.
The h=0 terminating seed is separately read as the standard constant
short seed; no nonzero-denominator assumption is passed through h=0. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Filter Set Blocks PositiveLightcone
open scoped Topology

lemma actual_harmonic_series{z:ℝ}(Z:z∈UnitOpen):
    HasSum (fun n:ℕ=>z^n/((n:ℝ)+1)) ((-Real.log (1-z))/z):=by
  have L:=Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos Z.1];exact Z.2 : |z|<1)
  convert L.div_const z using 1
  funext n
  rw [pow_succ]
  field_simp [Z.1.ne',show (n+1:ℝ)≠0 by positivity]

theorem actual_real_gauss_log_bound(h z:ℝ)(H:0<h)(Z:z∈UnitOpen):
    gaussRealSeries h 0 z≤realGaussBound h*((-Real.log (1-z))/z):=by
  have S:=actual_mixedGauss_real_summable H 0 Z.1.le Z.2
  have F:= (actual_harmonic_series Z).mul_left (realGaussBound h)
  unfold gaussRealSeries
  rw [←F.tsum_eq]
  apply S.tsum_le_tsum _ F.summable
  intro n
  calc
    _≤(realGaussBound h/((n:ℝ)+1))*z^n:=mul_le_mul_of_nonneg_right (actual_real_gauss_coeff_bound H n) (pow_nonneg Z.1.le _)
    _=_:=by ring

theorem actual_seed_log_bound(h z:ℝ)(H:0<h)(Z:z∈UnitOpen):
    ‖seed 0 0 (h:ℂ) (z:ℂ)‖≤realGaussBound h*((-Real.log (1-z))/z):=by
  have V:‖(z:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Z.1] using Z.2
  have G:=actual_mixedGauss_sum H 0 V
  have S:Summable (fun n:ℕ=>‖(coeff h 0 n:ℂ)*(z:ℂ)^n‖):=by
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg H 0 _),norm_pow,
      Real.norm_eq_abs,abs_of_pos Z.1] using actual_mixedGauss_real_summable H 0 Z.1.le Z.2
  have A:‖(gauss (h:ℂ) h (2*h)).sum z‖≤gaussRealSeries h 0 z:=by
    calc
      _=‖∑'n:ℕ,(coeff h 0 n:ℂ)*(z:ℂ)^n‖:=by rw [G.tsum_eq];simp
      _≤∑'n:ℕ,‖(coeff h 0 n:ℂ)*(z:ℂ)^n‖:=norm_tsum_le_tsum_norm S
      _=_:=by simp [gaussRealSeries,norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg H 0 _),norm_pow,
        Real.norm_eq_abs,abs_of_pos Z.1]
  have B:‖(z:ℂ)^(h:ℂ)‖≤1:=by
    rw [norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Z.1]
    exact Real.rpow_le_one Z.1.le Z.2.le H.le
  unfold seed
  simp only [add_zero,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) B).trans
  exact A.trans (actual_real_gauss_log_bound h z H Z)

lemma actual_constant_short_seed(z:ℂ):seed 0 0 0 z=1:=by
  unfold seed
  simp only [zero_add,mul_zero,Complex.cpow_zero,one_mul,gauss,ordinaryHypergeometric_sum_eq]
  rw [tsum_eq_single 0]
  · norm_num
  · intro n N
    simp [ascPochhammer_ne_zero_eval_zero ℂ N]

lemma scaled_log_limit(Δ:ℝ)(A:0<Δ):
    Tendsto (fun y:ℝ=>(1-y)^Δ*(-Real.log (1-y))/y) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have G: Tendsto (fun x:ℝ=>Real.log x*x^Δ) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_log_mul_rpow_nhdsGT_zero A
  have E:=G.comp complement_lightcone_filter
  have Y:Tendsto (fun y:ℝ=>y) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have V:=E.neg.div Y one_ne_zero
  change Tendsto (fun y:ℝ=> -(Real.log (1-y)*(1-y)^Δ)/y) (𝓝[<] 1) (𝓝 (-0/1)) at V
  convert V using 1
  · funext y;ring
  · norm_num

theorem actual_scaled_seed_zero(h Δ:ℝ)(H:0≤h)(A:0<Δ):
    Tendsto (fun y:ℝ=>((1-y)^Δ:ℝ) • seed 0 0 (h:ℂ) (y:ℂ)) (𝓝[<] 1) (𝓝 0):=by
  have F:∀ᶠ y:ℝ in 𝓝[<] 1,y∈UnitOpen:=Ioo_mem_nhdsLT (by norm_num)
  have Z:Tendsto (fun y:ℝ=>(1-y)^Δ) (𝓝[<] 1) (𝓝 0):=by
    have T:Tendsto (fun x:ℝ=>x^Δ) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [zero_rpow A.ne'] using (continuous_rpow_const A.le).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    exact T.comp complement_lightcone_filter
  by_cases E:h=0
  · subst h
    simpa [actual_constant_short_seed,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp Z
  · have hpos:0<h:=lt_of_le_of_ne H (Ne.symm E)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have B:= (scaled_log_limit Δ A).const_mul (realGaussBound h)
    rw [mul_zero] at B
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B (Eventually.of_forall fun _=>norm_nonneg _) (by
      filter_upwards [F] with y hy
      rw [norm_smul,Real.norm_of_nonneg (rpow_nonneg (by linarith [hy.2]) _)]
      calc
        _≤(1-y)^Δ*(realGaussBound h*((-Real.log (1-y))/y)):=
          mul_le_mul_of_nonneg_left (actual_seed_log_bound h y hpos hy) (rpow_nonneg (by linarith [hy.2]) _)
        _=_:=by ring)

#print axioms actual_seed_log_bound
#print axioms actual_constant_short_seed
#print axioms actual_scaled_seed_zero
end AdS5CFT4.SUSY.MarginalSpin
