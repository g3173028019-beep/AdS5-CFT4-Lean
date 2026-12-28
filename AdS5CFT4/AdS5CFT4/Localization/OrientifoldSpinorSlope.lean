import AdS5CFT4.Localization.OrientifoldSpinorSaddle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-! # Selected spinor planar log-density derivative
Derive the actual derivative under the compact measured semicircle
integral, with tanh bound and absolute integrability. A uniform
O(1/μ) estimate for the differentiated integrand yields the strong
response without interchanging the finite-rank annealed limit with
a derivative. That physical planar-saddle identification is external;
the exact finite-rank determinant was separately measured.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Localization.OrientifoldSpinorSlope
open OrientifoldSpinorSaddle

def integrand(μ y:ℝ):ℝ:=sqrt (4-y^2)*log (cosh (μ*y/4))
def localSlope(μ y:ℝ):ℝ:=(y/4)*tanh (μ*y/4)
def jet(μ y:ℝ):ℝ:=sqrt (4-y^2)*localSlope μ y

theorem actual_jet(μ y:ℝ):HasDerivAt (fun t↦integrand t y) (jet μ y) μ:=by
  have A:=((hasDerivAt_id' μ).mul_const (y/4)).cosh.log (cosh_pos _).ne'
  have D:=A.const_mul (sqrt (4-y^2))
  convert D using 1
  · funext t
    unfold integrand
    rw [show t*y/4=t*(y/4) by ring]
  · unfold jet localSlope
    rw [tanh_eq_sinh_div_cosh,show μ*y/4=μ*(y/4) by ring]
    ring
theorem jet_bound(μ y:ℝ):‖jet μ y‖ ≤ sqrt (4-y^2)*(|y|/4):=by
  unfold jet localSlope
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_div,abs_of_pos (by norm_num:0<(4:ℝ))]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (abs_tanh_lt_one _).le (by positivity)).trans_eq (mul_one _)) (sqrt_nonneg _)

theorem actual_density_deriv(μ:ℝ):
    HasDerivAt logDensity (semicircle (localSlope μ)) μ:=by
  have C (t:ℝ):Continuous (integrand t):=by unfold integrand;fun_prop (disch:=intro x;exact (cosh_pos _).ne')
  have D (t:ℝ):Continuous (jet t):=by
    unfold jet localSlope
    simp_rw [tanh_eq_sinh_div_cosh]
    fun_prop (disch:=intro x;exact (cosh_pos _).ne')
  have I:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a:=(-2:ℝ)) (b:=2) (μ:=volume)
    (F:=integrand) (F':=jet) (bound:=fun y↦sqrt (4-y^2)*(|y|/4)) (x₀:=μ) (s:=univ)
    Filter.univ_mem
    (Eventually.of_forall (fun t↦(C t).aestronglyMeasurable))
    ((C μ).intervalIntegrable ..) ((D μ).aestronglyMeasurable)
    (Eventually.of_forall (fun t _ m M↦jet_bound m t))
    ((by fun_prop : Continuous (fun y:ℝ↦sqrt (4-y^2)*(|y|/4))).intervalIntegrable ..)
    (Eventually.of_forall (fun t _ m M↦actual_jet m t))
  exact I.2.const_mul (1/(2*π))

theorem tanh_gap(x:ℝ):1-tanh x=2/(exp (2*x)+1):=by
  rw [tanh_eq,show 2*x=x+x by ring,exp_add,exp_neg]
  field_simp [(exp_pos x).ne',show exp x+ (exp x)⁻¹≠0 by positivity,
    show exp x*exp x+1≠0 by positivity]
  <;>ring
theorem even_slope(μ y:ℝ):localSlope μ y=(|y|/4)*tanh (μ*|y|/4):=by
  unfold localSlope
  rcases le_or_gt 0 y with Y|Y
  · rw [abs_of_nonneg Y]
  · rw [abs_of_neg Y,show μ*(-y)/4= -(μ*y/4) by ring,tanh_neg]
    ring

theorem slope_error{μ:ℝ}(M:0<μ)(y:ℝ):
    0≤|y|/4-localSlope μ y ∧ |y|/4-localSlope μ y≤1/μ:=by
  rw [even_slope]
  have E:|y|/4-(|y|/4)*tanh (μ*|y|/4)=(|y|/4)*(1-tanh (μ*|y|/4)):=by ring
  rw [E,tanh_gap,show 2*(μ*|y|/4)=μ*|y|/2 by ring]
  constructor
  · positivity
  · have A:0<exp (μ*|y|/2)+1:=by positivity
    apply (le_div_iff₀ M).2
    have B:μ*|y|/2≤exp (μ*|y|/2)+1:=by linarith [add_one_le_exp (μ*|y|/2)]
    have K:= (div_le_one A).2 B
    convert K using 1 <;>ring

theorem actual_slope_bounds{μ:ℝ}(M:0<μ):
    2/(3*π)-1/μ≤deriv logDensity μ ∧ deriv logDensity μ≤2/(3*π):=by
  have A:Continuous (localSlope μ):=by
    unfold localSlope
    simp_rw [tanh_eq_sinh_div_cosh]
    fun_prop (disch:=intro x;exact (cosh_pos _).ne')
  have B:Continuous (fun y:ℝ↦(1/4)*|y|+(-1/μ)):=by fun_prop
  have C:Continuous (fun y:ℝ↦(1/4)*|y|):=by fun_prop
  have U:=semicircle_mono A C (fun y↦by linarith [(slope_error M y).1])
  have L:=semicircle_mono B A (fun y↦by
    rw [show (1/4)*|y|+(-1/μ)=|y|/4-1/μ by ring]
    exact (sub_le_comm).mp (slope_error M y).2)
  rw [semicircle_scale,semicircle_abs] at U
  rw [semicircle_shift _ C,semicircle_scale,semicircle_abs] at L
  rw [(actual_density_deriv μ).deriv]
  have K:(1/4:ℝ)*(8/(3*π))=2/(3*π):=by ring
  rw [K] at U L
  exact ⟨by convert L using 1 <;> ring,U⟩
theorem strong_slope:Tendsto (deriv logDensity) atTop (𝓝 (2/(3*π))) :=by
  have H:=(tendsto_const_nhds (x:=(2/(3*π):ℝ))).sub tendsto_inv_atTop_zero
  rw [sub_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with μ M
    simpa [one_div] using (actual_slope_bounds M).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with μ M
    exact (actual_slope_bounds M).2

/-- The independent coupling convention λ_SO=2μ². The physical
half-BPS response operator B=λ∂λ log W/(2π²) is supplied. -/
theorem coupling_D(μ:ℝ):HasDerivAt (fun t:ℝ↦2*t^2) (4*μ) μ:=by
  have D:=((hasDerivAt_id' μ).pow 2).const_mul 2
  convert D using 1 <;>simp <;>ring
/-- Work directly in μ, where λ_SO=2μ² has the checked derivative
4μ. Thus the physical B response λ∂λ/(2π²) of the selected saddle
is n μ F'(μ)/(4π²). This uses the usual calculus change of variable;
we do not assert a derivative interchange with the finite-rank
annealed log observable. -/
def saddleB(n:ℕ)(μ:ℝ):ℝ:=(n:ℝ)*μ/(4*π^2)*deriv logDensity μ
theorem actual_response_scale{n:ℕ}(N:0<n){μ:ℝ}(M:0<μ):
    saddleB n μ/((n:ℝ)*μ)=deriv logDensity μ/(4*π^2):=by
  unfold saddleB
  field_simp [M.ne',Real.pi_ne_zero,show (n:ℝ)≠0 by positivity]
  <;>ring
theorem response_strong{n:ℕ}(N:0<n):
    Tendsto (fun μ↦saddleB n μ/((n:ℝ)*μ)) atTop (𝓝 (1/(6*π^3))) :=by
  have T:=strong_slope.div_const (4*π^2)
  rw [show (2/(3*π))/(4*π^2)=1/(6*π^3) by ring] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with μ M
  exact (actual_response_scale N M).symm
#print axioms actual_density_deriv
#print axioms actual_slope_bounds
#print axioms response_strong
end AdS5CFT4.Localization.OrientifoldSpinorSlope
