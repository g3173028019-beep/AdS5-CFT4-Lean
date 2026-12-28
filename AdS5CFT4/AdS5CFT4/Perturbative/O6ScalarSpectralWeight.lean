import AdS5CFT4.Perturbative.O6GammaRatioBound
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
/-! The actual positive relative-rapidity spectral weight in
BSV III arXiv:1402.3307 Eq.(68), with source strong-coupling
O(6) pentagon/Gamma factors treated as physical input. Absolute
integrability follows from the independently proved Euler
Gamma-product bound. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Strong
open Real MeasureTheory

def prefactor:ℝ:=3/(4*π^2)*(Real.Gamma (3/4))^2/(Real.Gamma (1/4))^2
def rapidityRatio(θ:ℝ):ℝ:=ratioSq (3/4) (θ/(2*π))
def spectralWeight(θ:ℝ):ℝ:=prefactor*θ*Real.tanh (θ/2)*rapidityRatio θ/(θ^2+π^2)

theorem prefactor_pos:0<prefactor:=by
  unfold prefactor
  positivity [Real.Gamma_pos_of_pos (by norm_num:0<(3/4:ℝ)),
    Real.Gamma_pos_of_pos (by norm_num:0<(1/4:ℝ))]

theorem rapidityRatio_pos(θ:ℝ):0<rapidityRatio θ:=ratioSq_pos _ _ (by norm_num)

theorem tanh_pair_nonneg(θ:ℝ):0≤θ*Real.tanh (θ/2):=by
  rw [Real.tanh_eq_sinh_div_cosh]
  by_cases H:0≤θ
  · exact mul_nonneg H (div_nonneg (sinh_nonneg_iff.mpr (by linarith)) (cosh_pos _).le)
  · have N:θ≤0:=le_of_lt (lt_of_not_ge H)
    exact mul_nonneg_of_nonpos_of_nonpos N (div_nonpos_of_nonpos_of_nonneg
      (sinh_nonpos_iff.mpr (by linarith)) (cosh_pos _).le)

theorem spectralWeight_nonneg(θ:ℝ):0≤spectralWeight θ:=by
  unfold spectralWeight
  rw [mul_assoc prefactor θ]
  exact div_nonneg (mul_nonneg (mul_nonneg prefactor_pos.le (tanh_pair_nonneg θ))
    (rapidityRatio_pos θ).le) (by positivity)

theorem spectralWeight_pos_one:0<spectralWeight 1:=by
  unfold spectralWeight
  rw [Real.tanh_eq_sinh_div_cosh]
  positivity [prefactor_pos,rapidityRatio_pos 1,sinh_pos_iff.mpr (by norm_num:0<(1/2:ℝ))]

def spectralMajor:ℝ:=prefactor*(2*π)*(3/4)*ratioAtZero (3/4)

theorem spectralMajor_pos:0<spectralMajor:=by
  unfold spectralMajor
  exact mul_pos (by positivity [prefactor_pos]) (ratioAtZero_pos _ (by norm_num))

theorem rapidityRatio_decay(θ:ℝ):
    |θ| * rapidityRatio θ≤2*π*(3/4)*ratioAtZero (3/4):=by
  have H:=gamma_ratio_bound (3/4) (θ/(2*π)) (by norm_num)
  rw [abs_div,abs_of_nonneg (show 0≤2*π by positivity),div_mul_eq_mul_div] at H
  have K:=(div_le_iff₀ (show 0<2*π by positivity)).mp H
  unfold rapidityRatio
  linarith only [K]

theorem spectralWeight_bound(θ:ℝ):spectralWeight θ≤spectralMajor/(θ^2+π^2):=by
  have A:θ*Real.tanh (θ/2)≤|θ|:=by
    calc
      _≤|θ*Real.tanh (θ/2)|:=le_abs_self _
      _≤_:=by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le
  have B:=mul_le_mul_of_nonneg_right A (rapidityRatio_pos θ).le
  have K:=B.trans (rapidityRatio_decay θ)
  unfold spectralWeight spectralMajor
  rw [mul_assoc prefactor θ,mul_assoc prefactor (θ*Real.tanh (θ/2))]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left K prefactor_pos.le).trans_eq (by ring)) (by positivity)

theorem gamma_vertical_cont(a:ℝ)(ha:0<a):Continuous (fun t:ℝ=>Complex.Gamma (vertical a t)):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  have H:∀ m:ℕ,vertical a t≠ -(m:ℂ):=by
    intro m E
    have V:=congrArg Complex.re E
    simp [vertical_re] at V
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact (Complex.continuousAt_Gamma _ H).comp (show ContinuousAt (vertical a) t from
    (show Continuous (vertical a) by unfold vertical;fun_prop).continuousAt)

theorem ratioSq_cont(a:ℝ)(ha:0<a):Continuous (ratioSq a):=by
  unfold ratioSq
  apply (gamma_vertical_cont a ha).norm.pow 2 |>.div ((gamma_vertical_cont (a+1/2) (by positivity)).norm.pow 2)
  intro t
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (vertical_Gamma_ne (a+1/2) t (by positivity)))

theorem spectralWeight_cont:Continuous spectralWeight:=by
  have A:Continuous rapidityRatio:=(ratioSq_cont (3/4) (by norm_num)).comp (by fun_prop)
  unfold spectralWeight
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch:=intro t;positivity)

theorem spectralWeight_L1:Integrable spectralWeight:=by
  apply (integrable_inv_one_add_sq.const_mul spectralMajor).mono' spectralWeight_cont.aestronglyMeasurable
  filter_upwards with θ
  rw [Real.norm_of_nonneg (spectralWeight_nonneg θ)]
  calc
    _≤spectralMajor/(θ^2+π^2):=spectralWeight_bound θ
    _≤spectralMajor/(1+θ^2):=div_le_div_of_nonneg_left spectralMajor_pos.le (by positivity)
      (by nlinarith [Real.pi_gt_three,sq_nonneg (π-3)])
    _=_:=by rw [div_eq_mul_inv]

def spectralMass:ℝ:=∫θ:ℝ,spectralWeight θ

theorem spectralMass_pos:0<spectralMass:=
  integral_pos_of_integrable_nonneg_ne_zero spectralWeight_cont spectralWeight_L1 spectralWeight_nonneg (ne_of_gt spectralWeight_pos_one)

#print axioms spectralWeight_L1
#print axioms spectralMass_pos
end AdS5CFT4.Perturbative.O6Strong
