import Mathlib
/-! # The genuine planar Wilson defect measure: strong-coupling saddle
Giombi–Komatsu, arXiv:1802.05201, eq. (6.2), gives the localized
topological circle measure proportional to sinh(L√(1−y²))/L, with
L=√λ=4πg and the untwisted real insertion variable y∈[-1,1].
This measure is the physical localization input. Since Real.sqrt
vanishes at negative arguments, the same density vanishes outside
the original interval. We prove every fixed-degree rescaled moment
converges by a uniform global Gaussian envelope, not a formal saddle
expansion, and make no statement about non-planar multi-trace mixing. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectTopSaddle
def rad (L x:ℝ):ℝ:=sqrt (1-x^2/L)
def K (L x:ℝ):ℝ:=exp (-L)*sinh (L*rad L x)
theorem K_split (L x:ℝ):K L x=(exp (L*rad L x-L)-exp (-L*rad L x-L))/2:=by
  unfold K
  rw [sinh_eq,show L*rad L x-L= -L+L*rad L x by ring,
      show -L*rad L x-L= -L+ -(L*rad L x) by ring,exp_add,exp_add]
  ring
theorem K_nonneg {L:ℝ}(H:0≤L)(x:ℝ):0≤K L x:=by
  unfold K rad
  exact mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr (mul_nonneg H (sqrt_nonneg _)))
theorem zero_of_outside {L x:ℝ}(H:0< L)(P:L<x^2):K L x=0:=by
  have R:1-x^2/L≤0:=by have Q:1≤x^2/L:=(le_div_iff₀ H).mpr (by linarith);linarith
  simp [K,rad,sqrt_eq_zero_of_nonpos R]
theorem K_bound {L:ℝ}(H:0< L)(x:ℝ):K L x≤exp (-x^2/2)/2:=by
  by_cases P:x^2≤L
  · have R:0≤1-x^2/L:=by have Q:x^2/L≤1:=(div_le_iff₀ H).mpr (by linarith);linarith
    have S:(rad L x)^2=1-x^2/L:=sq_sqrt R
    have E:L*(rad L x)^2=L-x^2:=by rw [S];field_simp [H.ne'] <;> ring
    have A:L*rad L x-L≤ -x^2/2:=by
      nlinarith only [E,mul_nonneg H.le (sq_nonneg (rad L x-1))]
    rw [K_split]
    have X:=exp_le_exp.mpr A
    linarith only [X,(exp_pos (-L*rad L x-L)).le]
  · rw [zero_of_outside H (lt_of_not_ge P)];positivity
theorem rad_limit (x:ℝ):Tendsto (fun L:ℝ ↦rad L x) atTop (𝓝 1):=by
  have H:Tendsto (fun L:ℝ ↦x^2/L) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (x^2)
  simpa [rad] using ((tendsto_const_nhds (x:=(1:ℝ))).sub H).sqrt
theorem exponent {L x:ℝ}(H:0< L)(P:x^2≤L):
    L*rad L x-L= -x^2/(1+rad L x):=by
  have R:0≤1-x^2/L:=by have Q:x^2/L≤1:=(div_le_iff₀ H).mpr (by linarith);linarith
  have S:(rad L x)^2=1-x^2/L:=sq_sqrt R
  have E:L*(rad L x)^2=L-x^2:=by rw [S];field_simp [H.ne'] <;> ring
  apply (eq_div_iff (by unfold rad;positivity :1+rad L x≠0)).mpr
  nlinarith only [E]
theorem exponent_limit (x:ℝ):
    Tendsto (fun L:ℝ ↦L*rad L x-L) atTop (𝓝 (-x^2/2)):=by
  have A:Tendsto (fun L:ℝ ↦ -x^2/(1+rad L x)) atTop (𝓝 (-x^2/2)):=by
    have D:Tendsto (fun L:ℝ ↦(1:ℝ)+rad L x) atTop (𝓝 2):=by
      convert (rad_limit x).const_add 1 using 1 <;> norm_num
    have C:Tendsto (fun _ :ℝ ↦ -x^2) atTop (𝓝 (-x^2)):=tendsto_const_nhds
    exact C.div D (by norm_num)
  apply A.congr';filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (x^2)] with L H P
  exact (exponent H P).symm
theorem backwards (x:ℝ):Tendsto (fun L:ℝ ↦exp (-L*rad L x-L)) atTop (𝓝 0):=by
  have A:Tendsto (fun L:ℝ ↦exp (-L)) atTop (𝓝 0):=tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds A
  · exact Eventually.of_forall (fun L ↦(exp_pos _).le)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L H
    apply exp_le_exp.mpr
    nlinarith only [mul_nonneg H (show 0≤rad L x from sqrt_nonneg _)]
theorem K_limit (x:ℝ):Tendsto (fun L:ℝ ↦K L x) atTop (𝓝 (exp (-x^2/2)/2)):=by
  simp_rw [K_split]
  simpa using (((exponent_limit x).rexp).sub (backwards x)).div_const 2
def J (L:ℝ)(n:ℕ):ℝ:=∫ y:ℝ,y^n*sinh (L*sqrt (1-y^2))
def scaled (L:ℝ)(n:ℕ):ℝ:=∫ x:ℝ,x^n*K L x
def G (n:ℕ):ℝ:=∫ x:ℝ,x^n*exp (-x^2/2)
theorem gaussL1 (n:ℕ):Integrable (fun x:ℝ ↦x^n*exp (-x^2/2)):=by
  have A:=integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) (s:=(n:ℝ)) (by linarith [show 0≤(n:ℝ) by positivity])
  simpa [Real.rpow_natCast,show (- (1/2:ℝ)) = -(1:ℝ)/2 by norm_num,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using A
theorem gaussian_bound_L1 (n:ℕ):Integrable (fun x:ℝ ↦|x|^n*exp (-x^2/2)/2):=by
  have A:Integrable (fun x:ℝ ↦‖x^n*exp (-x^2/2)‖):=(gaussL1 n).norm
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _)] at A
  exact A.div_const 2
theorem moment_limit (n:ℕ):Tendsto (fun L:ℝ ↦scaled L n) atTop (𝓝 (G n/2)):=by
  have A:=tendsto_integral_filter_of_dominated_convergence
     (μ:=volume) (l:=(atTop:Filter ℝ))
     (F:=fun L x ↦x^n*K L x) (f:=fun x ↦x^n*(exp (-x^2/2)/2))
     (fun x ↦|x|^n*exp (-x^2/2)/2)
     (Eventually.of_forall (fun L ↦by unfold K rad;fun_prop)) ?_ (gaussian_bound_L1 n) ?_
  · have E(x:ℝ):x^n*(exp (-x^2/2)/2)=(x^n*exp (-x^2/2))/2:=by ring
    simpa only [scaled,E,integral_div,G] using A
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
    exact ae_of_all _ fun x ↦by
      rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (K_nonneg H.le x)]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (K_bound H x) (by positivity)
  · exact ae_of_all _ fun x ↦(K_limit x).const_mul (x^n)
#print axioms K_limit
#print axioms moment_limit
end AdS5CFT4.Localization.DefectTopSaddle
