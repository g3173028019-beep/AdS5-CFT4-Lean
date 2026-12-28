import AdS5CFT4.Localization.BoundaryNeumannQuadraticSource
/-! Scalar strictly positive localized hemisphere weight, needed for
both electric and Fourier-dual descriptions of Abelian boundary
hypermultiplets (Waddell 2612.17536 eq.4.6–4.14). Actual real
quadratic-source domain and nonconstant measured variance, not a
postulated Gaussian measure. This single generic proof will serve
both measured weights. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter ENNReal
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter

structure Weight where
  w : ℝ→ℝ
  cont : Continuous w
  pos : ∀x,0<w x
  bound : ℝ
  bound_pos : 0<bound
  upper : ∀x,w x≤bound

def density(W:Weight)(b x:ℝ):ℝ:=exp (-b*x^2)*W.w x
def part(W:Weight)(b:ℝ):ℝ:=∫x:ℝ,density W b x
def μ(W:Weight)(b:ℝ):Measure ℝ:=volume.withDensity (fun x↦ENNReal.ofReal (density W b x))
def X(x:ℝ):ℝ:=x^2

theorem density_pos(W:Weight)(b x:ℝ):0<density W b x:=mul_pos (exp_pos _) (W.pos x)
theorem density_cont(W:Weight)(b:ℝ):Continuous (density W b):=by unfold density;exact (show Continuous (fun x:ℝ↦exp (-b*x^2)) by fun_prop).mul W.cont
theorem density_L1(W:Weight){b:ℝ}(B:0<b):Integrable (density W b):=by
  apply ((integrable_exp_neg_mul_sq B).mul_const W.bound).mono'
  · exact (density_cont W b).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (density_pos W b x)]
    exact mul_le_mul_of_nonneg_left (W.upper x) (exp_pos _).le
theorem part_pos(W:Weight){b:ℝ}(B:0<b):0<part W b:=by
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=(0:ℝ)) (density_cont W b) (density_L1 W B)
    (fun x↦(density_pos W b x).le) (density_pos W b 0).ne'

theorem shift_density(W:Weight)(b t x:ℝ):exp (t*X x)*density W b x=density W (b-t) x:=by
  unfold density X
  rw [←mul_assoc,←exp_add]
  congr 2;ring
theorem shifted_integrable(W:Weight){b t:ℝ}(T:t<b):
    Integrable (fun x↦exp (t*X x)) (μ W b):=by
  unfold μ
  rw [integrable_withDensity_iff_integrable_smul₀' (f:=fun x:ℝ↦ENNReal.ofReal (density W b x)) ((ENNReal.measurable_ofReal.comp (density_cont W b).measurable).aemeasurable) (by simp)]
  apply (density_L1 W (sub_pos.mpr T)).congr
  filter_upwards with x
  simp only [ENNReal.toReal_ofReal (density_pos W b x).le,smul_eq_mul]
  rw [mul_comm,shift_density]
theorem exp_domain(W:Weight)(b:ℝ):
    Iio b⊆interior (integrableExpSet X (μ W b)):=by
  apply interior_maximal _ isOpen_Iio
  intro t T;exact shifted_integrable W T

theorem shifted_mgf(W:Weight)(b t:ℝ):mgf X (μ W b) t=part W (b-t):=by
  unfold μ mgf part
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x:ℝ↦ENNReal.ofReal (density W b x))
    (ENNReal.measurable_ofReal.comp (density_cont W b).measurable) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (density_pos W b _).le,smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm,shift_density]
theorem mass_real(W:Weight)(b:ℝ):(μ W b).real univ=part W b:=by
  have A:=shifted_mgf W b 0
  simpa [mgf_zero'] using A

theorem all_source_moments(W:Weight){b t:ℝ}(T:t<b)(k:ℕ):
    iteratedDeriv k (mgf X (μ W b)) t=∫x:ℝ,(X x)^k*exp (t*X x) ∂μ W b:=
  iteratedDeriv_mgf (exp_domain W b T) k

def mean(W:Weight)(b:ℝ):ℝ:=(∫x,X x ∂μ W b)/(μ W b).real univ
def variance(W:Weight)(b:ℝ):ℝ:=(∫x,(X x)^2 ∂μ W b)/(μ W b).real univ-(mean W b)^2
theorem cgf_mean(W:Weight){b:ℝ}(B:0<b):
    deriv (cgf X (μ W b)) 0=mean W b:=deriv_cgf_zero (exp_domain W b (show (0:ℝ)∈Iio b from B))
theorem cgf_variance(W:Weight){b:ℝ}(B:0<b):
    iteratedDeriv 2 (cgf X (μ W b)) 0=variance W b:=by
  simpa [variance,cgf_mean W B,mgf_zero'] using iteratedDeriv_two_cgf (exp_domain W b (show (0:ℝ)∈Iio b from B))
theorem center_moment_integrable(W:Weight){b:ℝ}(B:0<b)(m:ℝ):
    Integrable (fun x↦(X x-m)^2) (μ W b):=by
  have H:=exp_domain W b (show (0:ℝ)∈Iio b from B)
  have I1:Integrable X (μ W b):=by simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet H 1
  have I2:Integrable (fun x↦(X x)^2) (μ W b):=by simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet H 2
  have I0:Integrable (fun _ : ℝ↦(1:ℝ)) (μ W b):=by simpa using shifted_integrable W (t:=0) B
  apply ((I2.sub (I1.const_mul (2*m))).add (I0.const_mul (m^2))).congr
  filter_upwards with x;change (X x)^2-2*m*X x+m^2*1=(X x-m)^2;ring

theorem strict_center(W:Weight){b:ℝ}(B:0<b)(m:ℝ):
    0<∫x,(X x-m)^2 ∂μ W b:=by
  have I:=center_moment_integrable W B m
  unfold μ at I ⊢
  rw [integrable_withDensity_iff_integrable_smul₀' (f:=fun x:ℝ↦ENNReal.ofReal (density W b x))
    ((ENNReal.measurable_ofReal.comp (density_cont W b).measurable).aemeasurable) (by simp)] at I
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x:ℝ↦ENNReal.ofReal (density W b x))
    (ENNReal.measurable_ofReal.comp (density_cont W b).measurable) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (density_pos W b _).le,smul_eq_mul] at I ⊢
  have C:Continuous (fun x↦density W b x*(X x-m)^2):=(density_cont W b).mul (((continuous_id.pow 2).sub continuous_const).pow 2)
  have N:0≤fun x↦density W b x*(X x-m)^2:=fun x↦mul_nonneg (density_pos W b x).le (sq_nonneg _)
  by_cases E:m=0
  · apply integral_pos_of_integrable_nonneg_ne_zero (x:=(1:ℝ)) C I N
    simp [X,E,(density_pos W b 1).ne']
  · apply integral_pos_of_integrable_nonneg_ne_zero (x:=(0:ℝ)) C I N
    simp [X,E,(density_pos W b 0).ne']

theorem variance_strict(W:Weight){b:ℝ}(B:0<b):0<variance W b:=by
  rw [←cgf_variance W B,iteratedDeriv_two_cgf_eq_integral (exp_domain W b (show (0:ℝ)∈Iio b from B))]
  simp only [zero_mul,exp_zero,mul_one,cgf_mean W B,mgf_zero',mass_real]
  exact div_pos (strict_center W B (mean W b)) (part_pos W B)

def hyperWeight(n:ℕ):Weight where
  w:=fun x↦(2*cosh (π*x))⁻¹^n
  cont:=by fun_prop (disch:=intro;positivity)
  pos:=fun x↦by positivity
  bound:=1
  bound_pos:=one_pos
  upper:=fun x↦pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [one_le_cosh (π*x)]))

#print axioms shifted_mgf
#print axioms all_source_moments
#print axioms variance_strict
end AdS5CFT4.Localization.BoundaryMatter
