import AdS5CFT4.SUSY.DOParameterSeed
/-! Actual uniform complex Gauss and derivative bounds over
a regular exchanged-weight interval, expressed by positive
convergent real Gauss functions at the FIXED cross-ratio
radius. The same verified majorants control the differentiated
seed, including the principal-log term. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Blocks

def seedBound(b s:ℝ)(z:ℂ):ℝ:=gaussRealSeries b (s+1) ‖z‖
def seedSlopeBound(b s:ℝ)(z:ℂ):ℝ:=
  ‖Complex.log z‖*seedBound b s z+(2*(b+s+1)/b)*gaussRealSeries b (s+2) ‖z‖

lemma gaussRealSeries_nonneg(b s r:ℝ)(hb:0<b)(hr:0≤r):0≤gaussRealSeries b s r:=by
  unfold gaussRealSeries
  exact tsum_nonneg fun n=>mul_nonneg (coeff_nonneg hb s n) (pow_nonneg hr n)

theorem actual_gauss_uniform_bound(b h s:ℝ)(hb:0<b)(hs:0≤s)(h0:b≤h)(h1:h≤b+1)
    {z:ℂ}(Z:‖z‖<1):
    ‖(gauss (h+s:ℝ) (h+s:ℝ) (2*(h:ℂ))).sum z‖≤seedBound b s z:=by
  have hh:=hb.trans_le h0
  have H:=actual_mixedGauss_sum hh s Z
  let f:=fun n:ℕ=>(coeff h s n:ℂ)*z^n
  let m:=fun n:ℕ=>coeff b (s+1) n*‖z‖^n
  have SM:Summable m:=actual_mixedGauss_real_summable hb _ (norm_nonneg z) Z
  have B(n:ℕ):‖f n‖≤m n:=by
    unfold f m
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg hh s n),norm_pow]
    have Q:=highCoeff_major (h0:=b) (g:=h-b) hb (by linarith) (by linarith) s n
    rw [abs_of_nonneg hs,show b+(h-b)=h by ring] at Q
    exact mul_le_mul_of_nonneg_right Q (pow_nonneg (norm_nonneg _) n)
  have S:Summable (fun n=>‖f n‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) B SM
  rw [←H.tsum_eq]
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum B SM)

theorem actual_gauss_slope_uniform_bound(b h s:ℝ)(hb:0<b)(hs:0≤s)(h0:b≤h)(h1:h≤b+1)
    {z:ℂ}(Z:‖z‖<1):
    ‖gaussParameterDerivative h s z‖≤(2*(b+s+1)/b)*gaussRealSeries b (s+2) ‖z‖:=by
  let f:=fun n:ℕ=>(coeffParameterDerivative h s n:ℂ)*z^n
  let m:=fun n:ℕ=>(2*(b+s+1)/b)*(coeff b (s+2) n*‖z‖^n)
  have SM:Summable m:=(actual_mixedGauss_real_summable hb _ (norm_nonneg z) Z).mul_left _
  have B(n:ℕ):‖f n‖≤m n:=by
    unfold f m
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    have Q:=mul_le_mul_of_nonneg_right (actual_coeff_derivative_major b h s hb hs h0 h1 n)
      (pow_nonneg (norm_nonneg z) n)
    convert Q using 1
    ring
  have S:Summable (fun n=>‖f n‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) B SM
  calc
    _≤∑'n,‖f n‖:=norm_tsum_le_tsum_norm S
    _≤∑'n,m n:=S.tsum_le_tsum B SM
    _=_:=by unfold m gaussRealSeries;rw [tsum_mul_left]

theorem actual_seed_uniform_bound(b h s:ℝ)(hb:0<b)(hs:0≤s)(h0:b≤h)(h1:h≤b+1)
    {z:ℂ}(Z:‖z‖<1):‖seed s s (h:ℂ) z‖≤seedBound b s z:=by
  have hh:=hb.trans_le h0
  have P:‖z^(h:ℂ)‖≤1:=by
    rw [norm_cpow_real]
    exact Real.rpow_le_one (norm_nonneg z) Z.le hh.le
  have G:=actual_gauss_uniform_bound b h s hb hs h0 h1 Z
  unfold seed
  rw [norm_mul,←Complex.ofReal_add]
  exact (mul_le_mul P G (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem actual_seed_slope_uniform_bound(b h s:ℝ)(hb:0<b)(hs:0≤s)(h0:b≤h)(h1:h≤b+1)
    {z:ℂ}(Z:‖z‖<1):‖seedParameterDerivative h s z‖≤seedSlopeBound b s z:=by
  have hh:=hb.trans_le h0
  have P:‖z^(h:ℂ)‖≤1:=by
    rw [norm_cpow_real]
    exact Real.rpow_le_one (norm_nonneg z) Z.le hh.le
  have G:=actual_gauss_uniform_bound b h s hb hs h0 h1 Z
  have D:=actual_gauss_slope_uniform_bound b h s hb hs h0 h1 Z
  unfold seedParameterDerivative seedSlopeBound
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right P (norm_nonneg _)).trans
  rw [one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left G (norm_nonneg _)) D

#print axioms actual_seed_uniform_bound
#print axioms actual_seed_slope_uniform_bound
end AdS5CFT4.SUSY.MarginalSpin
