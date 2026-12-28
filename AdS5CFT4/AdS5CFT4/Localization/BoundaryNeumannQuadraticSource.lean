import AdS5CFT4.Localization.BoundaryNeumannFree
import Mathlib.Probability.Moments.MGFAnalytic
/-! Exact positive hemisphere quadratic-source measure for the
pure Neumann U(N) half-BPS boundary, zero theta. This is the
literal old rational×hyperbolic Weyl integral, NOT a Gaussian
spectral law postulated from the exact free energy. Its full
Laplace domain s<a is established before differentiating. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Finset Matrix ENNReal
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryNeumann
open WallRootLimit (rootProd)

def precWidth(a:ℝ):ℝ:=sqrt a⁻¹
def precDensity{n:ℕ}(a t:ℝ)(x:cartan n):ℝ:=rawDensity (precWidth a) t x
def precPartition(n:ℕ)(a t:ℝ):ℝ:=rawPartition n (precWidth a) t
theorem precWidth_pos{a:ℝ}(A:0<a):0<precWidth a:=sqrt_pos.mpr (inv_pos.mpr A)
theorem precWidth_sq{a:ℝ}(A:0<a):(precWidth a)^2=a⁻¹:=sq_sqrt (inv_nonneg.mpr A.le)
theorem precDensity_form{n:ℕ}{a:ℝ}(A:0<a)(t:ℝ)(x:cartan n):
    precDensity a t x=exp (-a*halfsq x)*(vandermonde x).det*hyper t x:=by
  unfold precDensity rawDensity
  rw [precWidth_sq A,div_inv_eq_mul];ring_nf
theorem raw_nonneg{n:ℕ}(σ:ℝ){t:ℝ}(T:0≤t)(x:cartan n):0≤rawDensity σ t x:=by
  unfold rawDensity
  rw [mul_assoc,Matrix.det_vandermonde]
  simp_rw [←filter_lt_eq_Ioi]
  change 0≤exp (-(halfsq x)/σ^2)*(rootProd (fun i j↦x j-x i)*rootProd (fun i j↦2*sinh (t*(x j-x i)/2)))
  rw [←WallRootLimit.product]
  apply mul_nonneg (exp_pos _).le
  unfold rootProd
  apply prod_nonneg;intro i _
  apply prod_nonneg;intro j _
  rcases le_or_gt 0 (x j-x i) with P|P
  · exact mul_nonneg P (mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg T P) (by norm_num))))
  · exact mul_nonneg_of_nonpos_of_nonpos P.le (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sinh_nonpos_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos T P.le) (by norm_num))))
theorem raw_meas{n:ℕ}(σ t:ℝ):Measurable (rawDensity (n:=n) σ t):=by
  unfold rawDensity halfsq hyper rootProd
  simp_rw [Matrix.det_vandermonde]
  fun_prop
def precMeasure(n:ℕ)(a t:ℝ):Measure (cartan n):=volume.withDensity (fun x↦ENNReal.ofReal (precDensity a t x))
theorem shifted_source{n:ℕ}{a s:ℝ}(A:0<a)(S:s<a)(t:ℝ)(x:cartan n):
    exp (s*halfsq x)*precDensity a t x=precDensity (a-s) t x:=by
  rw [precDensity_form A,precDensity_form (sub_pos.mpr S)]
  rw [←mul_assoc,←mul_assoc,←exp_add]
  congr 3
  ring
theorem actual_exp_integrable(n:ℕ){a s:ℝ}(A:0<a)(S:s<a){t:ℝ}(T:0≤t):
    Integrable (fun x:cartan n↦exp (s*halfsq x)) (precMeasure n a t):=by
  unfold precMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan n↦ENNReal.ofReal (precDensity a t x))
    ((ENNReal.measurable_ofReal.comp (raw_meas (precWidth a) t)).aemeasurable) (by simp)]
  apply (originalIntegrable n (precWidth_pos (sub_pos.mpr S)) t).congr
  filter_upwards with x
  have N:0≤precDensity a t x:=raw_nonneg (precWidth a) T x
  simp only [ENNReal.toReal_ofReal N,smul_eq_mul]
  rw [mul_comm,shifted_source A S]
  rfl
theorem open_exp_domain(n:ℕ){a:ℝ}(A:0<a){t:ℝ}(T:0≤t):
    Iio a ⊆ interior (integrableExpSet (halfsq (n:=n)) (precMeasure n a t)):=by
  apply interior_maximal _ isOpen_Iio
  intro s S;exact actual_exp_integrable n A S T
theorem measured_source(n:ℕ){a s:ℝ}(A:0<a)(S:s<a){t:ℝ}(T:0≤t):
    mgf (halfsq (n:=n)) (precMeasure n a t) s=(n.factorial:ℝ)*precPartition n (a-s) t:=by
  unfold precMeasure mgf
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x:cartan n↦ENNReal.ofReal (precDensity a t x))
    (ENNReal.measurable_ofReal.comp (raw_meas (precWidth a) t)) (by simp)]
  have N(x:cartan n):0≤precDensity a t x:=raw_nonneg (precWidth a) T x
  simp_rw [ENNReal.toReal_ofReal (N _),smul_eq_mul]
  have E(x:cartan n):precDensity a t x*exp (s*halfsq x)=precDensity (a-s) t x:=by rw [mul_comm,shifted_source A S]
  simp_rw [E]
  unfold precPartition rawPartition precDensity
  field_simp [show (n.factorial:ℝ)≠0 by exact_mod_cast n.factorial_ne_zero]
theorem all_source_moments(n:ℕ){a s:ℝ}(A:0<a)(S:s<a){t:ℝ}(T:0≤t)(k:ℕ):
    iteratedDeriv k (mgf (halfsq (n:=n)) (precMeasure n a t)) s=
    ∫x:cartan n,(halfsq x)^k*exp (s*halfsq x) ∂precMeasure n a t:=
  iteratedDeriv_mgf (open_exp_domain n A T S) k

#print axioms raw_nonneg
#print axioms measured_source
#print axioms all_source_moments
end AdS5CFT4.Localization.BoundaryNeumann
