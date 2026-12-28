import AdS5CFT4.Perturbative.BESDressingWeak
/-! # All positive integer ordinary Bessel Fourier harmonics.
Uniform in the harmonic order n>0, the actual J_n(2x) is O(|x|).
For the even harmonic, subtract the exactly zero cosine period.
This elementary global bound is enough to construct every real BES
coefficient using the same positive Bose integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
def evenWave (n:ℕ) (x θ:ℝ):ℝ:=if n%2=0 then cos (2*x*cos θ) else sin (2*x*cos θ)
def shiftedWave (n:ℕ) (x θ:ℝ):ℝ:=if n%2=0 then cos (2*x*cos θ)-1 else sin (2*x*cos θ)
def allJ (n:ℕ) (x:ℝ):ℝ:=(((-1:ℝ)^(n/2))/π)*(∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*evenWave n x θ)
theorem allJ_one (x:ℝ):allJ 1 x=bessel1 x:=by unfold allJ evenWave bessel1;norm_num
theorem allJ_two (x:ℝ):allJ 2 x=bessel2 x:=by unfold allJ evenWave bessel2;norm_num <;>ring
theorem evenWave_cont (n:ℕ) (x:ℝ):Continuous (evenWave n x):=by unfold evenWave;split <;>fun_prop
theorem shiftedWave_cont (n:ℕ) (x:ℝ):Continuous (shiftedWave n x):=by unfold shiftedWave;split <;>fun_prop
theorem allJ_cont (n:ℕ):Continuous (allJ n):=by
  unfold allJ
  apply Continuous.const_mul
  have C:Continuous (fun p:ℝ×ℝ=>cos ((n:ℝ)*p.2)*evenWave n p.1 p.2):=by
    unfold evenWave;split <;>fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' C _ _
theorem cosine_period_zero {n:ℕ} (N:0<n):(∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ))=0:=by
  have D (θ:ℝ):HasDerivAt (fun u=>sin ((n:ℝ)*u)) ((n:ℝ)*cos ((n:ℝ)*θ)) θ:=by
    convert ((hasDerivAt_id' θ).const_mul (n:ℝ)).sin using 1 <;>ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun θ _=>D θ)
    ((show Continuous (fun θ=>(n:ℝ)*cos ((n:ℝ)*θ)) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,sin_nat_mul_pi,mul_zero,sin_zero,sub_self] at E
  exact (mul_eq_zero.mp E).resolve_left (by exact_mod_cast N.ne')
theorem all_shifted (n:ℕ) (N:0<n) (x:ℝ):allJ n x=(((-1:ℝ)^(n/2))/π)*(∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*shiftedWave n x θ):=by
  unfold allJ evenWave shiftedWave
  by_cases E:n%2=0
  · simp only [E,if_true]
    have F:(fun θ:ℝ=>cos ((n:ℝ)*θ)*(cos (2*x*cos θ)-1))=
      fun θ=>cos ((n:ℝ)*θ)*cos (2*x*cos θ)-cos ((n:ℝ)*θ):=by funext θ;ring
    rw [F,intervalIntegral.integral_sub ((show Continuous (fun θ:ℝ=>cos ((n:ℝ)*θ)*cos (2*x*cos θ)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun θ:ℝ=>cos ((n:ℝ)*θ)) by fun_prop).intervalIntegrable _ _),cosine_period_zero N,sub_zero]
  · simp [E]
theorem shiftedWave_bound (n:ℕ) (x θ:ℝ):|shiftedWave n x θ|≤2*|x|:=by
  have E:|2*x*cos θ|≤2*|x|:=by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one θ) (by positivity)).trans_eq (mul_one _)
  unfold shiftedWave
  split
  · have H:|cos (2*x*cos θ)-1|≤|2*x*cos θ|:=by simpa only [cos_zero,sub_zero] using abs_cos_sub_cos_le (2*x*cos θ) 0
    exact H.trans E
  · exact (abs_sin_le_abs).trans E
theorem allJ_small (n:ℕ) (N:0<n) (x:ℝ):|allJ n x|≤2*|x|:=by
  rw [all_shifted n N,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos pi_pos,←Real.norm_eq_abs]
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=π) (C:=2*|x|)
    (f:=fun θ=>cos ((n:ℝ)*θ)*shiftedWave n x θ) (fun θ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (abs_cos_le_one _) (shiftedWave_bound _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  calc _≤(1/π)*(2*|x| *|π-0|):=mul_le_mul_of_nonneg_left E (by positivity)
       _=_:=by rw [sub_zero,abs_of_pos pi_pos];field_simp
def allKernel (g:ℝ) (n m:ℕ) (t:ℝ):ℝ:=allJ (n+1) (g*t)*allJ (m+1) (g*t)/(t*(exp t-1))
theorem allKernel_meas (g:ℝ) (n m:ℕ):Measurable (allKernel g n m):=by
  unfold allKernel
  exact (((allJ_cont (n+1)).comp (continuous_const.mul continuous_id)).measurable.mul
    (((allJ_cont (m+1)).comp (continuous_const.mul continuous_id)).measurable)).div (by fun_prop)
theorem allKernel_bound (g:ℝ) (n m:ℕ) {t:ℝ} (T:0<t):
    ‖allKernel g n m t‖≤4*g^2*boseMoment 1 t:=by
  have P:0<t*(exp t-1):=mul_pos T (sub_pos.mpr (one_lt_exp_iff.mpr T))
  unfold allKernel
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos P]
  calc
    _≤((2*|g*t|)*(2*|g*t|))/(t*(exp t-1)):=by
      apply div_le_div_of_nonneg_right _ P.le
      exact mul_le_mul (allJ_small _ (by omega) _) (allJ_small _ (by omega) _) (abs_nonneg _) (by positivity)
    _=_:=by
      unfold boseMoment
      rw [abs_mul,abs_of_pos T,pow_one]
      field_simp [T.ne',(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne']
      nlinarith [sq_abs g]
theorem allKernel_L1 (g:ℝ) (n m:ℕ):IntegrableOn (allKernel g n m) (Ioi (0:ℝ)):=by
  apply ((bose_L1 1 (by decide)).const_mul (4*g^2)).mono' (allKernel_meas g n m).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact allKernel_bound _ _ _ T
def allCoefficient (g:ℝ) (n m:ℕ):ℝ:=2*(n+1)*(m+1)*cos (π*((m:ℝ)-n-1)/2)*
  (∫t in Ioi (0:ℝ),allKernel g n m t)
theorem allCoefficient23 (g:ℝ):allCoefficient g 0 1=actualC23 g:=by
  unfold allCoefficient actualC23 allKernel
  norm_num [allJ_one,allJ_two]
theorem allCoefficient_bound (g:ℝ) (n m:ℕ):|allCoefficient g n m|≤
    8*g^2*((n:ℝ)+1)*((m:ℝ)+1)*zeta 2:=by
  have E:∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),‖allKernel g n m t‖≤4*g^2*boseMoment 1 t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T;exact allKernel_bound _ _ _ T
  have F:=norm_integral_le_of_norm_le ((bose_L1 1 (by decide)).const_mul (4*g^2)) E
  rw [Real.norm_eq_abs,integral_const_mul,bose_eval 1 (by decide)] at F
  unfold allCoefficient
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤2*((n:ℝ)+1)*((m:ℝ)+1))]
  calc _≤(2*((n:ℝ)+1)*((m:ℝ)+1)*1)*(4*g^2*((Nat.factorial 1:ℝ)*zeta 2)):=mul_le_mul
          (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)) F (abs_nonneg _) (by positivity)
       _=_:=by norm_num;ring
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.allCoefficient_bound
