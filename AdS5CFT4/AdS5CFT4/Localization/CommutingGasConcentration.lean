import AdS5CFT4.Localization.CommutingGasMoments
/-! # Exact finite-N total-radius concentration of the effective gas
The scale Σ_i|x_i|²/N² is a measured random variable under the
true Jastrow-Gaussian effective density. The normalized second
moment about 1/2 gives an actual Chebyshev tail bound. This
concentrates an aggregate, not each eigenvalue separately.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingGasConcentration
open CommutingOrbitGram CommutingGasMeasure CommutingGasScaling CommutingGasMoments

def sample{n:ℕ}(x:V n):ℝ:=S x/(n:ℝ)^2
def deviation{n:ℕ}(x:V n):ℝ:= (sample x-1/2)^2*moment 0 1 x
def meanSqErr(n:ℕ):ℝ:=(∫x:V n,deviation x)/Z n 0 1

theorem deviation_expansion{n:ℕ}(N:0<n):
    deviation (n:=n)=(fun x:V n ↦(1/(n:ℝ)^4)*moment 2 1 x-(1/(n:ℝ)^2)*moment 1 1 x+(1/4)*moment 0 1 x):=by
  funext x;unfold deviation sample moment
  have R:0<(n:ℝ):=by exact_mod_cast N
  field_simp [R.ne'] <;>ring
theorem deviationL1{n:ℕ}(N:0<n):Integrable (deviation (n:=n)):=by
  rw [deviation_expansion N]
  exact (((moment_L1 (n:=n) (k:=2) (by norm_num)).const_mul (1/(n:ℝ)^4)).sub
    ((moment_L1 (n:=n) (k:=1) (by norm_num)).const_mul (1/(n:ℝ)^2))).add
    ((moment_L1 (n:=n) (k:=0) (by norm_num)).const_mul (1/4))

theorem actual_mse{n:ℕ}(N:0<n):meanSqErr n=(27*(n:ℝ)+10)/(4*(n:ℝ)^3):=by
  have I:Integrable (fun x:V n ↦1/(n:ℝ)^4*moment 2 1 x):=(moment_L1 (by norm_num)).const_mul _
  have J:Integrable (fun x:V n ↦1/(n:ℝ)^2*moment 1 1 x):=(moment_L1 (by norm_num)).const_mul _
  have K:Integrable (fun x:V n ↦(1/4)*moment 0 1 x):=(moment_L1 (by norm_num)).const_mul _
  have IJ:Integrable (fun x:V n ↦1/(n:ℝ)^4*moment 2 1 x-1/(n:ℝ)^2*moment 1 1 x):=I.sub J
  unfold meanSqErr
  rw [deviation_expansion N,integral_add IJ K,integral_sub I J,integral_const_mul,integral_const_mul,integral_const_mul]
  change ((1/(n:ℝ)^4)*Z n 2 1-(1/(n:ℝ)^2)*Z n 1 1+(1/4)*Z n 0 1)/Z n 0 1=_
  rw [add_div,sub_div,mul_div_assoc,mul_div_assoc,mul_div_assoc,second,mean,div_self (Z_pos n (a:=1) (by norm_num)).ne',shape_real]
  have R:0<(n:ℝ):=by exact_mod_cast N
  field_simp [R.ne'] <;>ring

theorem mse_limit:Tendsto meanSqErr atTop (𝓝 0):=by
  have H:=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have T:Tendsto (fun n:ℕ ↦(27/4)*((n:ℝ)⁻¹)^2+(5/2)*((n:ℝ)⁻¹)^3) atTop (𝓝 0):=by
    simpa using ((H.pow 2).const_mul (27/4)).add ((H.pow 3).const_mul (5/2))
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  rw [actual_mse N]
  have R:0<(n:ℝ):=by exact_mod_cast N
  field_simp [R.ne'] <;>ring

def event(n:ℕ)(ε:ℝ):Set (V n):={x | ε≤|sample x-1/2|}
def tail(n:ℕ)(ε:ℝ):ℝ:=(∫x in event n ε,moment 0 1 x)/Z n 0 1
theorem tail_bound{n:ℕ}(N:0<n){ε:ℝ}(E:0<ε):0≤tail n ε∧tail n ε≤meanSqErr n/ε^2:=by
  have P:=Z_pos n (a:=1) (by norm_num)
  have M:MeasurableSet (event n ε):=by
    unfold event sample S
    exact measurableSet_le measurable_const (by fun_prop)
  have H:∀x∈event n ε,ε^2*moment 0 1 x≤deviation x:=by
    intro x X
    have A:ε≤|sample x-1/2|:=X
    have B:ε^2≤(sample x-1/2)^2:=by nlinarith only [sq_abs (sample x-1/2),mul_nonneg (sub_nonneg.mpr A) (show 0≤|sample x-1/2|+ε by positivity)]
    unfold deviation
    exact mul_le_mul_of_nonneg_right B (moment_nonneg 1 x)
  have A:IntegrableOn (fun x:V n ↦ε^2*moment 0 1 x) (event n ε):=((moment_L1 (by norm_num)).const_mul _).integrableOn
  have B:IntegrableOn (deviation (n:=n)) (event n ε):=(deviationL1 N).integrableOn
  have C:(∫x in event n ε,ε^2*moment 0 1 x)≤∫x in event n ε,deviation x:=setIntegral_mono_on A B M H
  rw [integral_const_mul] at C
  have D:(∫x in event n ε,deviation x)≤∫x:V n,deviation x:=
    setIntegral_le_integral (deviationL1 N) (Eventually.of_forall (fun x ↦by unfold deviation;positivity [moment_nonneg (k:=0) 1 x]))
  unfold tail meanSqErr
  refine ⟨div_nonneg (integral_nonneg (moment_nonneg 1)) P.le,?_⟩
  apply (le_div_iff₀ (sq_pos_of_pos E)).mpr
  apply (le_div_iff₀ P).mpr
  have K:=C.trans D
  field_simp [P.ne']
  linarith only [K]

theorem convergence_in_probability{ε:ℝ}(E:0<ε):Tendsto (fun n:ℕ ↦tail n ε) atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ ↦meanSqErr n/ε^2) atTop (𝓝 0):=by
    simpa using mse_limit.div_const (ε^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n N;exact (tail_bound N E).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n N;exact (tail_bound N E).2

#print axioms actual_mse
#print axioms tail_bound
#print axioms convergence_in_probability
end AdS5CFT4.Localization.CommutingGasConcentration
